-- Prove2me | Definitions.hex_ee.hex_53.Def_OAIQ844VE569
-- name    : OAIQ844VE569
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T07:24:37.674979+00:00
-- url     : https://prove2.me/theorems/ee53b858-dbc2-5029-9b14-ee260b1120f9
-- title:
--   Definitions bundle OAIQ844VE569 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 564 declarations of OpenAI's Lean: 198 definitions and 366 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1039`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1042`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1055`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1065`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1097`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1099`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1158`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1162`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1163`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1184`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1195`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1213`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1219`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1236`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1238`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1242`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1246`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1257`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1301`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1312`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1322`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1327`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1338`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1349`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1350`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1381`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1383`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1393`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1401`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1412`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1422`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1429`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1435`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1445`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1462` and 158 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CongruenceCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruenceCorrection.lean), [`EffectiveVojta_Obstruction_NetworkExistence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/NetworkExistence.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE563` and `OAIQ844VE564` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE576`, `OAIQ844VE577` and `OAIQ844VE578`.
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

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruenceCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec47247_6126_1_404 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_305

omit hL in
@[reducible] noncomputable def ec47247_6126_1_406 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_305

omit hL in
@[reducible] noncomputable def ec47247_6126_1_417 :
    Nat :=
  ec47247_6126_1_404 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_455 :
    Nat :=
  ec47247_6126_1_406 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_516 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_435

omit hL in
@[reducible] noncomputable def ec47247_6126_1_559 :
    Nat :=
  ec47247_6126_1_406 ec47247_6126_1_1

omit hL in
@[reducible] noncomputable def ec47247_6126_1_580 :
    Nat :=
  ec47247_6126_1_404 ec47247_6126_1_1

omit hL in
@[reducible] noncomputable def ec47247_6126_1_592 :
    Nat :=
  Nat.mul (nat_lit 2) ec47247_6126_1_455

omit hL in
@[reducible] noncomputable def ec47247_6126_1_603 :
    Nat :=
  ec47247_6126_1_404 ec47247_6126_1_136

omit hL in
@[reducible] noncomputable def ec47247_6126_1_617 :
    Nat :=
  ec47247_6126_1_406 ec47247_6126_1_136

omit hL in
@[reducible] noncomputable def ec47247_6126_1_645 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_622

omit hL in
@[reducible] noncomputable def ec47247_6126_1_649 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_622

omit hL in
@[reducible] noncomputable def ec47247_6126_1_652 :
    Nat :=
  ec47247_6126_1_406 ec47247_6126_1_250

omit hL in
@[reducible] noncomputable def ec47247_6126_1_657 :
    Nat :=
  ec47247_6126_1_645 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_667 :
    Nat :=
  ec47247_6126_1_649 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_668 :
    Nat :=
  ec47247_6126_1_404 ec47247_6126_1_250

omit hL in
@[reducible] noncomputable def ec47247_6126_1_693 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_667

omit hL in
@[reducible] noncomputable def ec47247_6126_1_709 :
    Nat :=
  ec47247_6126_1_649 ec47247_6126_1_17

omit hL in
@[reducible] noncomputable def ec47247_6126_1_712 :
    Nat :=
  ec47247_6126_1_645 ec47247_6126_1_17

omit hL in
@[reducible] noncomputable def ec47247_6126_1_717 :
    Nat :=
  Nat.mul (nat_lit 2) ec47247_6126_1_657

omit hL in
@[reducible] noncomputable def ec47247_6126_1_724 :
    Nat :=
  ec47247_6126_1_516 ec47247_6126_1_241

omit hL in
@[reducible] noncomputable def ec47247_6126_1_743 :
    Nat :=
  ec47247_6126_1_516 ec47247_6126_1_362

omit hL in
@[reducible] noncomputable def ec47247_6126_1_747 :
    Nat :=
  ec47247_6126_1_645 ec47247_6126_1_120

omit hL in
@[reducible] noncomputable def ec47247_6126_1_762 :
    Nat :=
  ec47247_6126_1_649 ec47247_6126_1_120

omit hL in
@[reducible] noncomputable def ec47247_6126_1_765 :
    Nat :=
  ec47247_6126_1_76 ec47247_6126_1_693

omit hL in
@[reducible] noncomputable def ec47247_6126_1_775 :
    Nat :=
  ec47247_6126_1_645 ec47247_6126_1_231

omit hL in
@[reducible] noncomputable def ec47247_6126_1_785 :
    Nat :=
  ec47247_6126_1_649 ec47247_6126_1_231

omit hL in
@[reducible] noncomputable def ec47247_6126_1_829 :
    Nat :=
  ec47247_6126_1_645 ec47247_6126_1_315

omit hL in
@[reducible] noncomputable def ec47247_6126_1_851 :
    Nat :=
  ec47247_6126_1_649 ec47247_6126_1_315

omit hL in
@[reducible] noncomputable def ec47247_6126_1_876 :
    Nat :=
  Nat.add ec47247_6126_1_455 ec47247_6126_1_617

omit hL in
@[reducible] noncomputable def ec47247_6126_1_877 :
    Nat :=
  ec47247_6126_1_649 ec47247_6126_1_485

omit hL in
@[reducible] noncomputable def ec47247_6126_1_882 :
    Nat :=
  ec47247_6126_1_645 ec47247_6126_1_485

omit hL in
@[reducible] noncomputable def ec47247_6126_1_907 :
    Nat :=
  Nat.mul (nat_lit 2) ec47247_6126_1_877

omit hL in
@[reducible] noncomputable def ec47247_6126_1_914 :
    Nat :=
  ec47247_6126_1_645 ec47247_6126_1_541

omit hL in
@[reducible] noncomputable def ec47247_6126_1_922 :
    Nat :=
  Nat.add ec47247_6126_1_559 ec47247_6126_1_617

omit hL in
@[reducible] noncomputable def ec47247_6126_1_935 :
    Nat :=
  Nat.add ec47247_6126_1_603 ec47247_6126_1_592

omit hL in
@[reducible] noncomputable def ec47247_6126_1_993 :
    Nat :=
  ec47247_6126_1_74 ec47247_6126_1_935

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1039 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1020

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1042 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1020

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1055 :
    Nat :=
  ec47247_6126_1_1042 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1065 :
    Nat :=
  ec47247_6126_1_1039 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1097 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec47247_6126_1_1055

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1099 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_1065

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1111 :
    Nat :=
  ec47247_6126_1_1039 ec47247_6126_1_26

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1114 :
    Nat :=
  ec47247_6126_1_1042 ec47247_6126_1_26

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1115 :
    Nat :=
  Nat.mul (nat_lit 70) ec47247_6126_1_1065

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1139 :
    Nat :=
  ec47247_6126_1_1039 ec47247_6126_1_113

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1148 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_6126_1_1114

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1158 :
    Nat :=
  ec47247_6126_1_1042 ec47247_6126_1_113

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1162 :
    Nat :=
  Nat.mul (nat_lit 1) ec47247_6126_1_1111

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1163 :
    Nat :=
  Nat.mul (nat_lit 595) ec47247_6126_1_1111

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1184 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 413207067251093956138829)) ec47247_6126_1_1099

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1195 :
    Nat :=
  ec47247_6126_1_1039 ec47247_6126_1_242

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1213 :
    Nat :=
  Nat.add ec47247_6126_1_580 ec47247_6126_1_876

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1219 :
    Nat :=
  ec47247_6126_1_1042 ec47247_6126_1_242

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1236 :
    Nat :=
  Nat.mul (nat_lit 4) ec47247_6126_1_1195

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1238 :
    Nat :=
  Nat.add ec47247_6126_1_717 ec47247_6126_1_785

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1242 :
    Nat :=
  ec47247_6126_1_1042 ec47247_6126_1_390

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1246 :
    Nat :=
  Nat.add ec47247_6126_1_709 ec47247_6126_1_785

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1257 :
    Nat :=
  ec47247_6126_1_1039 ec47247_6126_1_390

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1301 :
    Nat :=
  Nat.mul (nat_lit 5) ec47247_6126_1_1242

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1312 :
    Nat :=
  ec47247_6126_1_1042 ec47247_6126_1_462

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1322 :
    Nat :=
  ec47247_6126_1_23 ec47247_6126_1_1238

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1327 :
    Nat :=
  ec47247_6126_1_1039 ec47247_6126_1_548

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1338 :
    Nat :=
  ec47247_6126_1_1042 ec47247_6126_1_548

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1349 :
    Nat :=
  Nat.add ec47247_6126_1_668 ec47247_6126_1_922

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1350 :
    Nat :=
  Nat.add ec47247_6126_1_747 ec47247_6126_1_829

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1381 :
    Nat :=
  ec47247_6126_1_1042 ec47247_6126_1_625

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1383 :
    Nat :=
  ec47247_6126_1_1039 ec47247_6126_1_625

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1393 :
    Nat :=
  Nat.add ec47247_6126_1_775 ec47247_6126_1_851

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1401 :
    Nat :=
  ec47247_6126_1_1042 ec47247_6126_1_672

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1412 :
    Nat :=
  ec47247_6126_1_1039 ec47247_6126_1_672

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1422 :
    Nat :=
  ec47247_6126_1_18 ec47247_6126_1_1393

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1429 :
    Nat :=
  ec47247_6126_1_1042 ec47247_6126_1_725

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1435 :
    Nat :=
  ec47247_6126_1_1039 ec47247_6126_1_725

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1445 :
    Nat :=
  Nat.add ec47247_6126_1_882 ec47247_6126_1_829

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1462 :
    Nat :=
  ec47247_6126_1_1039 ec47247_6126_1_745

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1464 :
    Nat :=
  ec47247_6126_1_1042 ec47247_6126_1_745

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1471 :
    Nat :=
  Nat.add ec47247_6126_1_829 ec47247_6126_1_907

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1516 :
    Nat :=
  ec47247_6126_1_1042 ec47247_6126_1_774

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1523 :
    Nat :=
  ec47247_6126_1_1039 ec47247_6126_1_774

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1550 :
    Nat :=
  Nat.mul (nat_lit 2) ec47247_6126_1_1462

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1565 :
    Nat → Nat :=
  Nat.add ec47247_6126_1_1516

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1575 :
    Nat :=
  ec47247_6126_1_1042 ec47247_6126_1_844

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1588 :
    Nat :=
  ec47247_6126_1_1039 ec47247_6126_1_844

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1603 :
    Nat :=
  ec47247_6126_1_1042 ec47247_6126_1_867

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1610 :
    Nat :=
  ec47247_6126_1_1039 ec47247_6126_1_867

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1631 :
    Nat :=
  ec47247_6126_1_1039 ec47247_6126_1_927

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1633 :
    Nat :=
  ec47247_6126_1_1042 ec47247_6126_1_927

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1649 :
    Nat :=
  ec47247_6126_1_1039 ec47247_6126_1_950

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1654 :
    Nat :=
  ec47247_6126_1_1042 ec47247_6126_1_950

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1659 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_6126_1_1633

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1683 :
    Nat :=
  Nat.add ec47247_6126_1_1350 ec47247_6126_1_709

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1703 :
    Nat :=
  ec47247_6126_1_74 ec47247_6126_1_1683

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1726 :
    Nat :=
  Nat.add ec47247_6126_1_914 ec47247_6126_1_1246

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1731 :
    Nat :=
  Nat.add ec47247_6126_1_1445 ec47247_6126_1_762

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1738 :
    Nat :=
  Nat.add ec47247_6126_1_765 ec47247_6126_1_1422

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1743 :
    Nat :=
  ec47247_6126_1_74 ec47247_6126_1_1726

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1758 :
    Nat :=
  Nat.add ec47247_6126_1_1148 ec47247_6126_1_1115

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1765 :
    Nat :=
  ec47247_6126_1_74 ec47247_6126_1_1731

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1779 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 850)) ec47247_6126_1_1758

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1785 :
    Nat :=
  Nat.add ec47247_6126_1_1097 ec47247_6126_1_1242

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1802 :
    Nat :=
  Nat.add ec47247_6126_1_1158 ec47247_6126_1_1236

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1808 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 22399)) ec47247_6126_1_1785

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1812 :
    Nat :=
  Nat.add ec47247_6126_1_1219 ec47247_6126_1_1257

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1818 :
    Nat :=
  ec47247_6126_1_60 ec47247_6126_1_1802

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1827 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 102399)) ec47247_6126_1_1812

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1833 :
    Nat :=
  Nat.add ec47247_6126_1_1349 ec47247_6126_1_1213

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1916 :
    Nat :=
  Nat.add ec47247_6126_1_1588 ec47247_6126_1_1162

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1920 :
    Nat :=
  Nat.add ec47247_6126_1_1338 ec47247_6126_1_1412

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1939 :
    Nat :=
  ec47247_6126_1_60 ec47247_6126_1_1920

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1943 :
    Nat :=
  Nat.add ec47247_6126_1_1429 ec47247_6126_1_1383

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1944 :
    Nat :=
  ec47247_6126_1_1565 ec47247_6126_1_1312

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1948 :
    Nat :=
  Nat.add ec47247_6126_1_1301 ec47247_6126_1_1523

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1957 :
    Nat :=
  Nat.add ec47247_6126_1_1659 ec47247_6126_1_1163

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1964 :
    Nat :=
  ec47247_6126_1_60 ec47247_6126_1_1943

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1965 :
    Nat :=
  ec47247_6126_1_47 ec47247_6126_1_1944

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1966 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 15999)) ec47247_6126_1_1948

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1979 :
    Nat :=
  ec47247_6126_1_6 ec47247_6126_1_1957

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1983 :
    Nat :=
  Nat.add ec47247_6126_1_1603 ec47247_6126_1_1327

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1990 :
    Nat :=
  Nat.add ec47247_6126_1_1464 ec47247_6126_1_1435

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2000 :
    Nat :=
  ec47247_6126_1_60 ec47247_6126_1_1990

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2002 :
    Nat :=
  ec47247_6126_1_60 ec47247_6126_1_1983

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2013 :
    Nat :=
  ec47247_6126_1_1565 ec47247_6126_1_1550

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2025 :
    Nat :=
  Nat.add ec47247_6126_1_1322 ec47247_6126_1_1703

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2026 :
    Nat :=
  ec47247_6126_1_73 ec47247_6126_1_2013

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2047 :
    Nat :=
  Nat.add ec47247_6126_1_1779 ec47247_6126_1_1184

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2079 :
    Nat :=
  Nat.add ec47247_6126_1_1610 ec47247_6126_1_1649

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2088 :
    Nat :=
  Nat.add ec47247_6126_1_1654 ec47247_6126_1_1631

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2107 :
    Nat :=
  Nat.add ec47247_6126_1_1765 ec47247_6126_1_1471

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2146 :
    Nat :=
  Nat.add ec47247_6126_1_1381 ec47247_6126_1_1916

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2152 :
    Nat :=
  ec47247_6126_1_60 ec47247_6126_1_2146

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2182 :
    Nat :=
  Nat.add ec47247_6126_1_2088 ec47247_6126_1_1139

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2193 :
    Nat :=
  ec47247_6126_1_60 ec47247_6126_1_2182

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2202 :
    Nat :=
  Nat.add ec47247_6126_1_1818 ec47247_6126_1_1827

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2232 :
    Nat :=
  Nat.add ec47247_6126_1_1575 ec47247_6126_1_2079

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2235 :
    Nat :=
  ec47247_6126_1_60 ec47247_6126_1_2232

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2241 :
    Nat :=
  Nat.add ec47247_6126_1_1964 ec47247_6126_1_1808

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2244 :
    Nat :=
  Nat.add ec47247_6126_1_1743 ec47247_6126_1_2025

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2267 :
    Nat :=
  Nat.add ec47247_6126_1_2107 ec47247_6126_1_1738

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2279 :
    Nat :=
  Nat.add ec47247_6126_1_1966 ec47247_6126_1_1979

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2281 :
    Nat :=
  Nat.add ec47247_6126_1_1939 ec47247_6126_1_2000

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2293 :
    Nat :=
  Nat.add ec47247_6126_1_2026 ec47247_6126_1_1965

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2348 :
    Nat :=
  Nat.add ec47247_6126_1_2002 ec47247_6126_1_2193

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2430 :
    Nat :=
  Nat.add ec47247_6126_1_2047 ec47247_6126_1_2281

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2432 :
    Nat :=
  Nat.add ec47247_6126_1_2235 ec47247_6126_1_2152

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2455 :
    Nat :=
  Nat.add ec47247_6126_1_2293 ec47247_6126_1_2202

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2456 :
    Nat :=
  Nat.add ec47247_6126_1_2279 ec47247_6126_1_2241

omit hL in
theorem ec47247_6126_1_2490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 553406695424) ec47247_6126_1_234 (ec47247_6126_1_1868 P) ec47247_6126_1_45 ec47247_6126_1_424 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1934 P ec47247_6126_1_45 (ec47247_6126_1_1086 P) ec47247_6126_1_424 (ec47247_6126_1_2364 P)

omit hL in
theorem ec47247_6126_1_2495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2493 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2493 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_236 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_294 (ec47247_6126_1_2493 P)

omit hL in
theorem ec47247_6126_1_2496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2493 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2493 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_373 (ec47247_6126_1_2493 P)

omit hL in
theorem ec47247_6126_1_2497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2493 P) ec47247_6126_1_236 (ec47247_6126_1_2493 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_355 (ec47247_6126_1_2493 P)

omit hL in
theorem ec47247_6126_1_2499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2493 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2493 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_236 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_352 (ec47247_6126_1_2493 P)

omit hL in
theorem ec47247_6126_1_2500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2498 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_2498 P)

omit hL in
theorem ec47247_6126_1_2501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2498 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2498 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2498 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_2498 P)

omit hL in
theorem ec47247_6126_1_2507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec47247_6126_1_348 (ec47247_6126_1_1909 P) ec47247_6126_1_132 ec47247_6126_1_821 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1975 P ec47247_6126_1_132 ec47247_6126_1_739 ec47247_6126_1_821 (ec47247_6126_1_2388 P)

omit hL in
theorem ec47247_6126_1_2518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec47247_6126_1_305 (ec47247_6126_1_2515 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec47247_6126_1_305 (ec47247_6126_1_2515 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 36) ec47247_6126_1_305 (ec47247_6126_1_2515 P)

omit hL in
theorem ec47247_6126_1_2519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec47247_6126_1_305 (ec47247_6126_1_2515 P) ec47247_6126_1_305 (ec47247_6126_1_2515 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 36) ec47247_6126_1_305 (ec47247_6126_1_2515 P)

omit hL in
theorem ec47247_6126_1_2521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec47247_6126_1_305 (ec47247_6126_1_2515 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec47247_6126_1_305 (ec47247_6126_1_2515 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_305 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 36) ec47247_6126_1_305 (ec47247_6126_1_2515 P)

omit hL in
theorem ec47247_6126_1_2522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec47247_6126_1_305 (ec47247_6126_1_2515 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec47247_6126_1_305 (ec47247_6126_1_2515 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_305 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 36) ec47247_6126_1_305 (ec47247_6126_1_2515 P)

omit hL in
theorem ec47247_6126_1_2523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2520 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2520 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2520 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_6126_1_2520 P)

omit hL in
theorem ec47247_6126_1_2524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2520 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2520 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_2520 P)

omit hL in
theorem ec47247_6126_1_2525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2520 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2520 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2520 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_6126_1_2520 P)

omit hL in
theorem ec47247_6126_1_2526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2520 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2520 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2520 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_2520 P)

omit hL in
theorem ec47247_6126_1_2527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec47247_6126_1_385 (ec47247_6126_1_1771 P) ec47247_6126_1_50 ec47247_6126_1_437 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1839 P ec47247_6126_1_50 (ec47247_6126_1_220 P) ec47247_6126_1_437 (ec47247_6126_1_2460 P)

omit hL in
theorem ec47247_6126_1_2528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_286 (ec47247_6126_1_335 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1274 P) (Nat.add ec47247_6126_1_593 ec47247_6126_1_642) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_1274 P) ec47247_6126_1_286 (ec47247_6126_1_335 P) ec47247_6126_1_593 ec47247_6126_1_642 (ec47247_6126_1_1288 P ec47247_6126_1_177 ec47247_6126_1_427 (nat_lit 3519) (ec47247_6126_1_1281 P ec47247_6126_1_34 ec47247_6126_1_177 (ec47247_6126_1_405 P) (ec47247_6126_1_2046 P))) (ec47247_6126_1_1302 P (ec47247_6126_1_235 P) ec47247_6126_1_536 (nat_lit 256) (ec47247_6126_1_1265 P ec47247_6126_1_108 (ec47247_6126_1_235 P) (ec47247_6126_1_750 P) (ec47247_6126_1_1275 P)))

omit hL in
theorem ec47247_6126_1_2540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 553406695424) ec47247_6126_1_234 (ec47247_6126_1_1868 P)) ec47247_6126_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_234 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1937 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 553406695424)) (ec47247_6126_1_2490 P)

omit hL in
theorem ec47247_6126_1_2548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec47247_6126_1_348 (ec47247_6126_1_1909 P) ec47247_6126_1_40 ec47247_6126_1_474 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1975 P ec47247_6126_1_40 ec47247_6126_1_266 ec47247_6126_1_474 (ec47247_6126_1_2507 P)

omit hL in
theorem ec47247_6126_1_2553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 540911616) ec47247_6126_1_385 (ec47247_6126_1_1771 P)) ec47247_6126_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_385 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1842 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 540911616)) (ec47247_6126_1_2527 P)

omit hL in
theorem ec47247_6126_1_2556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec47247_6126_1_140 (ec47247_6126_1_2117 P)) (ec47247_6126_1_1413 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_140 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2131 P (nat_lit 1) (ec47247_6126_1_1413 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec47247_6126_1_2469 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2558 :
    Nat :=
  Nat.add ec47247_6126_1_2348 ec47247_6126_1_2432

omit hL in
theorem ec47247_6126_1_2588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6126_1_237 (ec47247_6126_1_1056 P)) (Nat.add ec47247_6126_1_930 ec47247_6126_1_858) Bool.true → @LT.lt.{0} Real Real.instLT ec47247_6126_1_286 (ec47247_6126_1_194 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_339 (ec47247_6126_1_1056 P) (Nat.add ec47247_6126_1_930 ec47247_6126_1_858) ec47247_6126_1_286 (ec47247_6126_1_194 P) (Nat.mul (nat_lit 3519) ec47247_6126_1_491) (Nat.mul (nat_lit 256) ec47247_6126_1_327) (ec47247_6126_1_1302 P ec47247_6126_1_177 ec47247_6126_1_491 (nat_lit 3519) (ec47247_6126_1_1265 P ec47247_6126_1_34 ec47247_6126_1_177 (ec47247_6126_1_405 P) (ec47247_6126_1_2046 P))) (ec47247_6126_1_1288 P (ec47247_6126_1_126 P) ec47247_6126_1_327 (nat_lit 256) (ec47247_6126_1_1281 P (nat_lit 1) (ec47247_6126_1_126 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec47247_6126_1_2224 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true)

omit hL in
theorem ec47247_6126_1_2590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1597 P) (Nat.mul (Nat.succ (nat_lit 255)) ec47247_6126_1_870) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1601 P ec47247_6126_1_870 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6126_1_1597 P) (ec47247_6126_1_247 P) (ec47247_6126_1_770 P) ec47247_6126_1_543 ec47247_6126_1_583 (ec47247_6126_1_1600 P (ec47247_6126_1_126 P) ec47247_6126_1_426 (nat_lit 300) (ec47247_6126_1_1584 P ec47247_6126_1_42 (ec47247_6126_1_126 P) ec47247_6126_1_454 (ec47247_6126_1_2174 P))) (ec47247_6126_1_1593 P ec47247_6126_1_121 (ec47247_6126_1_770 P) (ec47247_6126_1_756 P) (ec47247_6126_1_1589 P)) (ec47247_6126_1_601 P))

omit hL in
theorem ec47247_6126_1_2608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 85774360) ec47247_6126_1_348 (ec47247_6126_1_1909 P)) ec47247_6126_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_348 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1973 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 85774360)) (ec47247_6126_1_2548 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2612 :
    Nat :=
  Nat.add ec47247_6126_1_2430 ec47247_6126_1_2455

omit hL in
theorem ec47247_6126_1_2653 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_286 (ec47247_6126_1_194 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1597 P) (Nat.add ec47247_6126_1_436 ec47247_6126_1_591) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_1597 P) ec47247_6126_1_286 (ec47247_6126_1_194 P) ec47247_6126_1_436 ec47247_6126_1_591 (ec47247_6126_1_1600 P ec47247_6126_1_177 ec47247_6126_1_333 (nat_lit 3519) (ec47247_6126_1_1584 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec47247_6126_1_2316 P))) (ec47247_6126_1_1602 P (ec47247_6126_1_126 P) ec47247_6126_1_478 (nat_lit 256) (ec47247_6126_1_1593 P ec47247_6126_1_42 (ec47247_6126_1_126 P) ec47247_6126_1_454 (ec47247_6126_1_2174 P)))

omit hL in
theorem ec47247_6126_1_2657 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec47247_6126_1_224 (ec47247_6126_1_1396 P)) (Nat.add ec47247_6126_1_898 ec47247_6126_1_940) Bool.true → @LT.lt.{0} Real Real.instLT ec47247_6126_1_291 (ec47247_6126_1_816 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4531024) ec47247_6126_1_224 (ec47247_6126_1_1396 P) (Nat.add ec47247_6126_1_898 ec47247_6126_1_940) ec47247_6126_1_291 (ec47247_6126_1_816 P) (Nat.mul (nat_lit 263925) ec47247_6126_1_336) (Nat.mul (nat_lit 64) ec47247_6126_1_551) (ec47247_6126_1_1602 P ec47247_6126_1_177 ec47247_6126_1_336 (nat_lit 263925) (ec47247_6126_1_1593 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec47247_6126_1_2316 P))) (ec47247_6126_1_1600 P (ec47247_6126_1_770 P) ec47247_6126_1_551 (nat_lit 64) (ec47247_6126_1_1584 P ec47247_6126_1_121 (ec47247_6126_1_770 P) (ec47247_6126_1_756 P) (ec47247_6126_1_1589 P))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true)

omit hL in
theorem ec47247_6126_1_2660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2341 P) ec47247_6126_1_140 (ec47247_6126_1_2248 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2352 P ec47247_6126_1_140 (ec47247_6126_1_1756 P) (ec47247_6126_1_2248 P) (ec47247_6126_1_2353 P)

omit hL in
theorem ec47247_6126_1_2664 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6126_1_237 (ec47247_6126_1_1551 P)) ec47247_6126_1_1454 Bool.true → @LT.lt.{0} Real Real.instLT ec47247_6126_1_286 (ec47247_6126_1_335 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_339 (ec47247_6126_1_1551 P) ec47247_6126_1_1454 ec47247_6126_1_286 (ec47247_6126_1_335 P) ec47247_6126_1_457 ec47247_6126_1_609 (ec47247_6126_1_1684 P ec47247_6126_1_177 ec47247_6126_1_388 (nat_lit 3519) (ec47247_6126_1_1663 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec47247_6126_1_2363 P))) (ec47247_6126_1_1682 P (ec47247_6126_1_235 P) ec47247_6126_1_557 (nat_lit 256) (ec47247_6126_1_1671 P ec47247_6126_1_108 (ec47247_6126_1_235 P) ec47247_6126_1_1253 (ec47247_6126_1_1664 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true)

omit hL in
theorem ec47247_6126_1_2669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P) ec47247_6126_1_799 (ec47247_6126_1_2329 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2409 P ec47247_6126_1_799 (ec47247_6126_1_770 P) (ec47247_6126_1_2329 P) (ec47247_6126_1_2401 P)

omit hL in
theorem ec47247_6126_1_2671 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_286 ec47247_6126_1_902 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1666 P) (Nat.add ec47247_6126_1_449 ec47247_6126_1_539) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_1666 P) ec47247_6126_1_286 ec47247_6126_1_902 ec47247_6126_1_449 ec47247_6126_1_539 (ec47247_6126_1_1682 P ec47247_6126_1_177 ec47247_6126_1_327 (nat_lit 3519) (ec47247_6126_1_1671 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec47247_6126_1_2363 P))) (ec47247_6126_1_1684 P ec47247_6126_1_869 ec47247_6126_1_491 (nat_lit 256) (ec47247_6126_1_1663 P ec47247_6126_1_34 ec47247_6126_1_869 ec47247_6126_1_442 (ec47247_6126_1_2230 P)))

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2688 :
    Nat :=
  Nat.add ec47247_6126_1_2456 ec47247_6126_1_2558

omit hL in
theorem ec47247_6126_1_2692 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P) ec47247_6126_1_622 (ec47247_6126_1_2690 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P)

omit hL in
theorem ec47247_6126_1_2694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_622 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P)

omit hL in
theorem ec47247_6126_1_2695 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_622 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P)

omit hL in
theorem ec47247_6126_1_2696 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P)

omit hL in
theorem ec47247_6126_1_2697 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2693 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2693 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_2693 P)

omit hL in
theorem ec47247_6126_1_2698 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2693 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2693 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2693 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_6126_1_2693 P)

omit hL in
theorem ec47247_6126_1_2699 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_2693 P)

omit hL in
theorem ec47247_6126_1_2700 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2693 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2693 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6126_1_2693 P)

omit hL in
theorem ec47247_6126_1_2701 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2693 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2693 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_6126_1_2693 P)

omit hL in
theorem ec47247_6126_1_2702 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_2693 P)

omit hL in
theorem ec47247_6126_1_2704 :
    @LT.lt.{0} Real Real.instLT ec47247_6126_1_802 ec47247_6126_1_292 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec47247_6126_1_141 ec47247_6126_1_1094 (Nat.add ec47247_6126_1_482 ec47247_6126_1_359) ec47247_6126_1_802 ec47247_6126_1_292 (Nat.mul (nat_lit 10) ec47247_6126_1_342) (Nat.mul (nat_lit 7) ec47247_6126_1_240) (ec47247_6126_1_1286 ec47247_6126_1_739 ec47247_6126_1_342 (nat_lit 10) (ec47247_6126_1_1277 ec47247_6126_1_84 ec47247_6126_1_739 ec47247_6126_1_410 ec47247_6126_1_1263)) (ec47247_6126_1_1305 ec47247_6126_1_177 ec47247_6126_1_240 (nat_lit 7) (ec47247_6126_1_1270 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec47247_6126_1_2057)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_6126_1_1268 ec47247_6126_1_778 ec47247_6126_1_267 ec47247_6126_1_482 ec47247_6126_1_359 (ec47247_6126_1_1305 ec47247_6126_1_739 ec47247_6126_1_382 (nat_lit 100) (ec47247_6126_1_1270 ec47247_6126_1_84 ec47247_6126_1_739 ec47247_6126_1_410 ec47247_6126_1_1263)) (ec47247_6126_1_1286 ec47247_6126_1_177 ec47247_6126_1_204 (nat_lit 70) (ec47247_6126_1_1277 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec47247_6126_1_2057)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

omit hL in
theorem ec47247_6126_1_2712 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_824 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec47247_6126_1_138 ec47247_6126_1_1218 (Nat.add ec47247_6126_1_515 ec47247_6126_1_704) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_824 (nat_lit 0) (ec47247_6126_1_158 ec47247_6126_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec47247_6126_1_1356) (ec47247_6126_1_1360 ec47247_6126_1_65 ec47247_6126_1_824 ec47247_6126_1_419 ec47247_6126_1_1362) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_6126_1_1356 ec47247_6126_1_515 ec47247_6126_1_704 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_6126_1_1356 ec47247_6126_1_358 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_6126_1_1356 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 (nat_lit 0) ec47247_6126_1_251 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec47247_6126_1_1356) (ec47247_6126_1_1354 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec47247_6126_1_2109) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_6126_1_1356 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec47247_6126_1_177) ec47247_6126_1_824 ec47247_6126_1_364 ec47247_6126_1_344 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_6126_1_1356 ec47247_6126_1_177 ec47247_6126_1_208 (nat_lit 1000000) (ec47247_6126_1_1360 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec47247_6126_1_2109)) (ec47247_6126_1_1354 ec47247_6126_1_65 ec47247_6126_1_824 ec47247_6126_1_419 ec47247_6126_1_1362) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec47247_6126_1_824 ec47247_6126_1_177 Bool.false (nat_lit 1000000) (nat_lit 0) ec47247_6126_1_786)))

omit hL in
theorem ec47247_6126_1_2714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2341 P) ec47247_6126_1_13 (ec47247_6126_1_1513 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2352 P ec47247_6126_1_13 (ec47247_6126_1_2110 P) (ec47247_6126_1_1513 P) (ec47247_6126_1_2660 P)

omit hL in
theorem ec47247_6126_1_2729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_155 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_824 (ec47247_6126_1_155 P) ec47247_6126_1_2712 (ec47247_6126_1_888 P)

omit hL in
theorem ec47247_6126_1_2730 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec47247_6126_1_824) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_155 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec47247_6126_1_824 (ec47247_6126_1_155 P) (ec47247_6126_1_888 P) ec47247_6126_1_2712

omit hL in
theorem ec47247_6126_1_2731 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2493 P) ec47247_6126_1_140 (ec47247_6126_1_2289 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2496 P ec47247_6126_1_140 (ec47247_6126_1_2286 P) (ec47247_6126_1_2289 P) (ec47247_6126_1_2497 P)

omit hL in
theorem ec47247_6126_1_2733 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1652828269004375827054000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1652828269004375827054000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1652828269004375827054000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1020 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)

omit hL in
theorem ec47247_6126_1_2734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1652828269004375827054000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1652828269004375827054000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1652828269004375827054000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1020 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)

omit hL in
theorem ec47247_6126_1_2735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1652828269004375827054000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1652828269004375827054000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1652828269004375827054000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)

omit hL in
theorem ec47247_6126_1_2736 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P) ec47247_6126_1_1020 (ec47247_6126_1_2713 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)

omit hL in
theorem ec47247_6126_1_2737 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_2732 P)

omit hL in
theorem ec47247_6126_1_2738 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_2732 P)

omit hL in
theorem ec47247_6126_1_2739 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_2732 P)

omit hL in
theorem ec47247_6126_1_2740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_6126_1_2732 P)

omit hL in
theorem ec47247_6126_1_2741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_2732 P)

omit hL in
theorem ec47247_6126_1_2742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_2732 P)

omit hL in
theorem ec47247_6126_1_2743 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_6126_1_2732 P)

omit hL in
theorem ec47247_6126_1_2744 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_2732 P)

omit hL in
theorem ec47247_6126_1_2745 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6126_1_2732 P)

omit hL in
theorem ec47247_6126_1_2746 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_155 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_2 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec47247_6126_1_155 P) (ec47247_6126_1_2 P) (ec47247_6126_1_72 P) (ec47247_6126_1_2729 P)

omit hL in
theorem ec47247_6126_1_2748 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_6126_1_2 P) ec47247_6126_1_131) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6126_1_594 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_155 P) (ec47247_6126_1_2 P) (ec47247_6126_1_2729 P) (ec47247_6126_1_72 P))

omit hL in
theorem ec47247_6126_1_2750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_732 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_2748 P) (ec47247_6126_1_90 P)

omit hL in
theorem ec47247_6126_1_2751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_732 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec47247_6126_1_732 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_90 P) (ec47247_6126_1_2748 P)

omit hL in
theorem ec47247_6126_1_2753 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) ec47247_6126_1_739 ec47247_6126_1_1111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec47247_6126_1_739) (Nat.mul n ec47247_6126_1_1111) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2744 P ec47247_6126_1_739 ec47247_6126_1_1111

omit hL in
theorem ec47247_6126_1_2759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P) ec47247_6126_1_752 (ec47247_6126_1_2297 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2409 P ec47247_6126_1_752 ec47247_6126_1_103 (ec47247_6126_1_2297 P) (ec47247_6126_1_2669 P)

omit hL in
theorem ec47247_6126_1_2760 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec47247_6126_1_305 (ec47247_6126_1_2515 P) ec47247_6126_1_250 (ec47247_6126_1_2342 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2518 P ec47247_6126_1_250 (ec47247_6126_1_2286 P) (ec47247_6126_1_2342 P) (ec47247_6126_1_2519 P)

omit hL in
theorem ec47247_6126_1_2761 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2132 P) (Nat.add ec47247_6126_1_354 ec47247_6126_1_334) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6126_1_2132 P) (ec47247_6126_1_1452 P) (ec47247_6126_1_1756 P) ec47247_6126_1_354 ec47247_6126_1_334 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_2132 P) (ec47247_6126_1_1413 P) ec47247_6126_1_217 (nat_lit 2) (ec47247_6126_1_2133 P (nat_lit 1) (ec47247_6126_1_1413 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec47247_6126_1_2469 P))) (ec47247_6126_1_2131 P ec47247_6126_1_13 (ec47247_6126_1_1756 P) (ec47247_6126_1_1513 P) (ec47247_6126_1_2129 P)) (ec47247_6126_1_2264 P)

omit hL in
theorem ec47247_6126_1_2762 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1274 P) (Nat.mul (Nat.succ (nat_lit 255)) ec47247_6126_1_773) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_1274 P) ec47247_6126_1_773 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_1274 P) (ec47247_6126_1_235 P) (ec47247_6126_1_126 P) ec47247_6126_1_557 ec47247_6126_1_388 (ec47247_6126_1_1281 P ec47247_6126_1_108 (ec47247_6126_1_235 P) (ec47247_6126_1_750 P) (ec47247_6126_1_1275 P)) (ec47247_6126_1_1265 P (nat_lit 1) (ec47247_6126_1_126 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec47247_6126_1_2224 P)) (ec47247_6126_1_2746 P))

omit hL in
theorem ec47247_6126_1_2765 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_111 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8) ec47247_6126_1_119 (ec47247_6126_1_678 P) (Nat.add ec47247_6126_1_310 ec47247_6126_1_684) (ec47247_6126_1_111 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_180 ec47247_6126_1_0) (nat_lit 0) (ec47247_6126_1_814 P ec47247_6126_1_0 (ec47247_6126_1_111 P) (ec47247_6126_1_206 P) (ec47247_6126_1_819 P)) (ec47247_6126_1_828 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_822 P) ec47247_6126_1_310 ec47247_6126_1_684 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_822 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (nat_lit 0) ec47247_6126_1_233 (ec47247_6126_1_828 P) (ec47247_6126_1_814 P (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec47247_6126_1_1621 P)) (ec47247_6126_1_2750 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_6126_1_822 P) (ec47247_6126_1_111 P) (ec47247_6126_1_81 P) ec47247_6126_1_387 ec47247_6126_1_249 (ec47247_6126_1_817 P ec47247_6126_1_0 (ec47247_6126_1_111 P) (ec47247_6126_1_206 P) (ec47247_6126_1_819 P)) (ec47247_6126_1_817 P (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec47247_6126_1_1621 P)) (ec47247_6126_1_19 P)))

omit hL in
theorem ec47247_6126_1_2766 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2493 P) ec47247_6126_1_13 (ec47247_6126_1_2123 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2496 P ec47247_6126_1_13 (ec47247_6126_1_1756 P) (ec47247_6126_1_2123 P) (ec47247_6126_1_2731 P)

omit hL in
theorem ec47247_6126_1_2767 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1666 P) (Nat.mul (Nat.succ (nat_lit 255)) ec47247_6126_1_834) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_1666 P) ec47247_6126_1_834 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_1666 P) ec47247_6126_1_869 (ec47247_6126_1_235 P) ec47247_6126_1_427 ec47247_6126_1_536 (ec47247_6126_1_1671 P ec47247_6126_1_34 ec47247_6126_1_869 ec47247_6126_1_442 (ec47247_6126_1_2230 P)) (ec47247_6126_1_1663 P ec47247_6126_1_108 (ec47247_6126_1_235 P) ec47247_6126_1_1253 (ec47247_6126_1_1664 P)) (ec47247_6126_1_2730 P))

omit hL in
theorem ec47247_6126_1_2771 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P) ec47247_6126_1_703 (ec47247_6126_1_2259 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2409 P ec47247_6126_1_703 ec47247_6126_1_91 (ec47247_6126_1_2259 P) (ec47247_6126_1_2759 P)

omit hL in
theorem ec47247_6126_1_2777 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec47247_6126_1_305 (ec47247_6126_1_2515 P) ec47247_6126_1_136 (ec47247_6126_1_2247 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2518 P ec47247_6126_1_136 (ec47247_6126_1_1756 P) (ec47247_6126_1_2247 P) (ec47247_6126_1_2760 P)

omit hL in
theorem ec47247_6126_1_2778 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec47247_6126_1_305 (ec47247_6126_1_2515 P)) (ec47247_6126_1_1756 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_305 ec47247_6126_1_136) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2521 P ec47247_6126_1_136 (ec47247_6126_1_1756 P) (ec47247_6126_1_2247 P) (ec47247_6126_1_2760 P)

omit hL in
theorem ec47247_6126_1_2781 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P)) (ec47247_6126_1_235 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_853 ec47247_6126_1_663) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2407 P ec47247_6126_1_663 (ec47247_6126_1_235 P) (ec47247_6126_1_2211 P) (ec47247_6126_1_2771 P)

omit hL in
theorem ec47247_6126_1_2782 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P) ec47247_6126_1_663 (ec47247_6126_1_2211 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2409 P ec47247_6126_1_663 (ec47247_6126_1_235 P) (ec47247_6126_1_2211 P) (ec47247_6126_1_2771 P)

omit hL in
theorem ec47247_6126_1_2786 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec47247_6126_1_305 (ec47247_6126_1_2515 P) ec47247_6126_1_1 (ec47247_6126_1_1494 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2518 P ec47247_6126_1_1 (ec47247_6126_1_2110 P) (ec47247_6126_1_1494 P) (ec47247_6126_1_2777 P)

omit hL in
theorem ec47247_6126_1_2788 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P) ec47247_6126_1_628 (ec47247_6126_1_2113 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2409 P ec47247_6126_1_628 (ec47247_6126_1_823 P) (ec47247_6126_1_2113 P) (ec47247_6126_1_2782 P)

omit hL in
theorem ec47247_6126_1_2789 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P) ec47247_6126_1_541 (ec47247_6126_1_2599 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2696 P ec47247_6126_1_541 (ec47247_6126_1_2394 P) (ec47247_6126_1_2599 P) (ec47247_6126_1_2692 P)

omit hL in
theorem ec47247_6126_1_2795 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P) ec47247_6126_1_568 (ec47247_6126_1_2023 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2409 P ec47247_6126_1_568 ec47247_6126_1_101 (ec47247_6126_1_2023 P) (ec47247_6126_1_2788 P)

omit hL in
theorem ec47247_6126_1_2799 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec47247_6126_1_305 (ec47247_6126_1_2515 P)) (ec47247_6126_1_1413 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_305 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2521 P (nat_lit 1) (ec47247_6126_1_1413 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec47247_6126_1_2786 P)

omit hL in
theorem ec47247_6126_1_2803 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1756 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec47247_6126_1_140 (ec47247_6126_1_2117 P) ec47247_6126_1_980 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1756 P) (nat_lit 0) ec47247_6126_1_381 (ec47247_6126_1_2135 P) (ec47247_6126_1_2468 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec47247_6126_1_2213 P Bool.true Bool.false (ec47247_6126_1_2158 P Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_2132 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1413 P) (nat_lit 0) ec47247_6126_1_221 (ec47247_6126_1_2136 P) (ec47247_6126_1_2556 P) (ec47247_6126_1_1776 P))) (ec47247_6126_1_2761 P))

omit hL in
theorem ec47247_6126_1_2805 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_739) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_853 ec47247_6126_1_461) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2408 P ec47247_6126_1_461 ec47247_6126_1_739 (ec47247_6126_1_1800 P) (ec47247_6126_1_2795 P)

omit hL in
theorem ec47247_6126_1_2806 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P)) ec47247_6126_1_739 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_853 ec47247_6126_1_461) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2407 P ec47247_6126_1_461 ec47247_6126_1_739 (ec47247_6126_1_1800 P) (ec47247_6126_1_2795 P)

omit hL in
theorem ec47247_6126_1_2807 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P) ec47247_6126_1_461 (ec47247_6126_1_1800 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2409 P ec47247_6126_1_461 ec47247_6126_1_739 (ec47247_6126_1_1800 P) (ec47247_6126_1_2795 P)

omit hL in
theorem ec47247_6126_1_2808 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P) ec47247_6126_1_950 (ec47247_6126_1_2703 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2735 P ec47247_6126_1_950 (ec47247_6126_1_2287 P) (ec47247_6126_1_2703 P) (ec47247_6126_1_2736 P)

omit hL in
theorem ec47247_6126_1_2812 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P) ec47247_6126_1_332 (ec47247_6126_1_1685 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2409 P ec47247_6126_1_332 (ec47247_6126_1_92 P) (ec47247_6126_1_1685 P) (ec47247_6126_1_2807 P)

omit hL in
theorem ec47247_6126_1_2813 :
    @LT.lt.{0} Real Real.instLT ec47247_6126_1_258 ec47247_6126_1_184 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec47247_6126_1_232 ec47247_6126_1_959 (Nat.add ec47247_6126_1_942 ec47247_6126_1_941) ec47247_6126_1_258 ec47247_6126_1_184 (Nat.mul (nat_lit 61479) ec47247_6126_1_304) (Nat.mul (nat_lit 6400) ec47247_6126_1_446) (ec47247_6126_1_1187 ec47247_6126_1_177 ec47247_6126_1_304 (nat_lit 61479) (ec47247_6126_1_1171 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec47247_6126_1_2177)) (ec47247_6126_1_1190 ec47247_6126_1_91 ec47247_6126_1_446 (nat_lit 6400) (ec47247_6126_1_1181 ec47247_6126_1_31 ec47247_6126_1_91 ec47247_6126_1_476 ec47247_6126_1_1988)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_6126_1_1170 ec47247_6126_1_942 ec47247_6126_1_941 Bool.true Bool.false (ec47247_6126_1_1216 ec47247_6126_1_881 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_6126_1_1170 ec47247_6126_1_256 ec47247_6126_1_171 ec47247_6126_1_492 ec47247_6126_1_620 (ec47247_6126_1_1190 ec47247_6126_1_177 ec47247_6126_1_392 (nat_lit 20493) (ec47247_6126_1_1181 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec47247_6126_1_2177)) (ec47247_6126_1_1187 ec47247_6126_1_103 ec47247_6126_1_586 (nat_lit 12800) (ec47247_6126_1_1171 ec47247_6126_1_146 ec47247_6126_1_103 ec47247_6126_1_729 ec47247_6126_1_1183)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec47247_6126_1_209 ec47247_6126_1_1361 (Nat.add ec47247_6126_1_889 ec47247_6126_1_979) ec47247_6126_1_256 ec47247_6126_1_171 (Nat.mul (nat_lit 20493) ec47247_6126_1_377) (Nat.mul (nat_lit 12800) ec47247_6126_1_526) (ec47247_6126_1_1555 ec47247_6126_1_177 ec47247_6126_1_377 (nat_lit 20493) (ec47247_6126_1_1546 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec47247_6126_1_2324)) (ec47247_6126_1_1556 ec47247_6126_1_103 ec47247_6126_1_526 (nat_lit 12800) (ec47247_6126_1_1534 ec47247_6126_1_127 ec47247_6126_1_103 ec47247_6126_1_1116 ec47247_6126_1_1519)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_6126_1_1543 ec47247_6126_1_889 ec47247_6126_1_979 Bool.true Bool.false (ec47247_6126_1_1563 ec47247_6126_1_832 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_6126_1_1543 ec47247_6126_1_276 ec47247_6126_1_778 ec47247_6126_1_494 ec47247_6126_1_540 (ec47247_6126_1_1556 ec47247_6126_1_177 ec47247_6126_1_298 (nat_lit 69) (ec47247_6126_1_1534 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec47247_6126_1_2324)) (ec47247_6126_1_1555 ec47247_6126_1_739 ec47247_6126_1_495 (nat_lit 100) (ec47247_6126_1_1546 ec47247_6126_1_56 ec47247_6126_1_739 ec47247_6126_1_473 ec47247_6126_1_2168)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec47247_6126_1_1563 ec47247_6126_1_924 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec47247_6126_1_1543 ec47247_6126_1_780 ec47247_6126_1_174 ec47247_6126_1_552 ec47247_6126_1_619 (ec47247_6126_1_1556 ec47247_6126_1_739 ec47247_6126_1_450 (nat_lit 594) (ec47247_6126_1_1534 ec47247_6126_1_56 ec47247_6126_1_739 ec47247_6126_1_473 ec47247_6126_1_2168)) (ec47247_6126_1_1555 ec47247_6126_1_103 ec47247_6126_1_571 (nat_lit 256) (ec47247_6126_1_1546 ec47247_6126_1_127 ec47247_6126_1_103 ec47247_6126_1_1116 ec47247_6126_1_1519)) ec47247_6126_1_517)))))) (ec47247_6126_1_1216 ec47247_6126_1_880 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_6126_1_1170 ec47247_6126_1_187 ec47247_6126_1_91 ec47247_6126_1_605 ec47247_6126_1_422 (ec47247_6126_1_1190 ec47247_6126_1_103 ec47247_6126_1_573 (nat_lit 6) (ec47247_6126_1_1181 ec47247_6126_1_146 ec47247_6126_1_103 ec47247_6126_1_729 ec47247_6126_1_1183)) (ec47247_6126_1_1171 ec47247_6126_1_31 ec47247_6126_1_91 ec47247_6126_1_476 ec47247_6126_1_1988) ec47247_6126_1_279)))

omit hL in
theorem ec47247_6126_1_2820 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P) ec47247_6126_1_228 (ec47247_6126_1_994 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2409 P ec47247_6126_1_228 ec47247_6126_1_869 (ec47247_6126_1_994 P) (ec47247_6126_1_2812 P)

omit hL in
theorem ec47247_6126_1_2821 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P) ec47247_6126_1_485 (ec47247_6126_1_2560 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2696 P ec47247_6126_1_485 (ec47247_6126_1_1641 P) (ec47247_6126_1_2560 P) (ec47247_6126_1_2789 P)

omit hL in
theorem ec47247_6126_1_2826 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P) ec47247_6126_1_152 (ec47247_6126_1_697 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2409 P ec47247_6126_1_152 ec47247_6126_1_177 (ec47247_6126_1_697 P) (ec47247_6126_1_2820 P)

omit hL in
theorem ec47247_6126_1_2828 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P) ec47247_6126_1_12 ec47247_6126_1_297 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2409 P ec47247_6126_1_12 (ec47247_6126_1_126 P) ec47247_6126_1_297 (ec47247_6126_1_2826 P)

omit hL in
theorem ec47247_6126_1_2837 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P) ec47247_6126_1_927 (ec47247_6126_1_2689 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2735 P ec47247_6126_1_927 ec47247_6126_1_103 (ec47247_6126_1_2689 P) (ec47247_6126_1_2808 P)

omit hL in
theorem ec47247_6126_1_2841 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P) ec47247_6126_1_315 (ec47247_6126_1_2534 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2696 P ec47247_6126_1_315 (ec47247_6126_1_1844 P) (ec47247_6126_1_2534 P) (ec47247_6126_1_2821 P)

omit hL in
theorem ec47247_6126_1_2842 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1844 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_622 ec47247_6126_1_315) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2694 P ec47247_6126_1_315 (ec47247_6126_1_1844 P) (ec47247_6126_1_2534 P) (ec47247_6126_1_2821 P)

omit hL in
theorem ec47247_6126_1_2854 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P)) (ec47247_6126_1_1756 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_622 ec47247_6126_1_231) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2695 P ec47247_6126_1_231 (ec47247_6126_1_1756 P) (ec47247_6126_1_2492 P) (ec47247_6126_1_2841 P)

omit hL in
theorem ec47247_6126_1_2855 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P) ec47247_6126_1_231 (ec47247_6126_1_2492 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2696 P ec47247_6126_1_231 (ec47247_6126_1_1756 P) (ec47247_6126_1_2492 P) (ec47247_6126_1_2841 P)

omit hL in
theorem ec47247_6126_1_2859 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P) ec47247_6126_1_867 (ec47247_6126_1_2686 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2735 P ec47247_6126_1_867 (ec47247_6126_1_255 P) (ec47247_6126_1_2686 P) (ec47247_6126_1_2837 P)

omit hL in
theorem ec47247_6126_1_2864 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P) ec47247_6126_1_120 (ec47247_6126_1_2360 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2696 P ec47247_6126_1_120 (ec47247_6126_1_2140 P) (ec47247_6126_1_2360 P) (ec47247_6126_1_2855 P)

omit hL in
theorem ec47247_6126_1_2873 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1470 (Nat.add ec47247_6126_1_989 ec47247_6126_1_1830) (Bool.or Bool.true Bool.true) :=
  ec47247_6126_1_1498 ec47247_6126_1_989 ec47247_6126_1_1830 Bool.true Bool.true (ec47247_6126_1_1499 ec47247_6126_1_916 Bool.true (nat_lit 38399) (ec47247_6126_1_1504 ec47247_6126_1_276 ec47247_6126_1_167 ec47247_6126_1_574 ec47247_6126_1_640 (ec47247_6126_1_1724 (nat_lit 69) ec47247_6126_1_2445) (ec47247_6126_1_1509 ec47247_6126_1_100 ec47247_6126_1_532 (nat_lit 100) (ec47247_6126_1_1469 ec47247_6126_1_15 ec47247_6126_1_100 ec47247_6126_1_486 ec47247_6126_1_2310)) (ec47247_6126_1_321 ec47247_6126_1_1363 (Nat.add ec47247_6126_1_926 ec47247_6126_1_859) ec47247_6126_1_276 ec47247_6126_1_167 (Nat.mul (nat_lit 69) ec47247_6126_1_464) (Nat.mul (nat_lit 100) ec47247_6126_1_367) (ec47247_6126_1_1570 ec47247_6126_1_177 ec47247_6126_1_464 (nat_lit 69) (ec47247_6126_1_1525 ec47247_6126_1_27 ec47247_6126_1_177 ec47247_6126_1_371 ec47247_6126_1_2166)) (ec47247_6126_1_1560 ec47247_6126_1_100 ec47247_6126_1_367 (nat_lit 100) (ec47247_6126_1_1518 (nat_lit 1) ec47247_6126_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec47247_6126_1_2307)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_6126_1_1536 ec47247_6126_1_926 ec47247_6126_1_859 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_6126_1_1536 ec47247_6126_1_276 ec47247_6126_1_778 ec47247_6126_1_537 ec47247_6126_1_639 (ec47247_6126_1_1560 ec47247_6126_1_177 ec47247_6126_1_425 (nat_lit 69) (ec47247_6126_1_1518 ec47247_6126_1_27 ec47247_6126_1_177 ec47247_6126_1_371 ec47247_6126_1_2166)) (ec47247_6126_1_1570 ec47247_6126_1_739 ec47247_6126_1_524 (nat_lit 100) (ec47247_6126_1_1525 ec47247_6126_1_144 ec47247_6126_1_739 ec47247_6126_1_731 ec47247_6126_1_1549)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_6126_1_1536 ec47247_6126_1_808 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_6126_1_1536 ec47247_6126_1_739 ec47247_6126_1_100 ec47247_6126_1_522 ec47247_6126_1_329 (ec47247_6126_1_1518 ec47247_6126_1_144 ec47247_6126_1_739 ec47247_6126_1_731 ec47247_6126_1_1549) (ec47247_6126_1_1525 (nat_lit 1) ec47247_6126_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec47247_6126_1_2307) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec47247_6126_1_1498 ec47247_6126_1_1092 ec47247_6126_1_1419 Bool.true Bool.false (ec47247_6126_1_1499 ec47247_6126_1_1024 Bool.true (nat_lit 99) (ec47247_6126_1_1504 ec47247_6126_1_258 ec47247_6126_1_184 ec47247_6126_1_569 ec47247_6126_1_696 (ec47247_6126_1_1724 (nat_lit 61479) ec47247_6126_1_2445) (ec47247_6126_1_1509 ec47247_6126_1_91 ec47247_6126_1_664 (nat_lit 6400) (ec47247_6126_1_1469 ec47247_6126_1_223 ec47247_6126_1_91 ec47247_6126_1_970 ec47247_6126_1_1463)) ec47247_6126_1_2813)) (ec47247_6126_1_1499 ec47247_6126_1_1373 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_6126_1_1470 ec47247_6126_1_416 ec47247_6126_1_101 ec47247_6126_1_1007 ec47247_6126_1_607 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec47247_6126_1_1470 ec47247_6126_1_160 ec47247_6126_1_91 ec47247_6126_1_636 ec47247_6126_1_682 (ec47247_6126_1_1492 ec47247_6126_1_100 ec47247_6126_1_544 (nat_lit 6) (ec47247_6126_1_1475 ec47247_6126_1_15 ec47247_6126_1_100 ec47247_6126_1_486 ec47247_6126_1_2310)) (ec47247_6126_1_1475 ec47247_6126_1_223 ec47247_6126_1_91 ec47247_6126_1_970 ec47247_6126_1_1463)) (ec47247_6126_1_1469 ec47247_6126_1_109 ec47247_6126_1_101 ec47247_6126_1_734 ec47247_6126_1_2153) ec47247_6126_1_514)))

omit hL in
theorem ec47247_6126_1_2877 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) ec47247_6126_1_1750 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_1781 ec47247_6126_1_1750) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2411 P ec47247_6126_1_1781 ec47247_6126_1_1750 Bool.false Bool.false (ec47247_6126_1_2419 P ec47247_6126_1_1757 Bool.false (nat_lit 953599) (ec47247_6126_1_2418 P ec47247_6126_1_869 (ec47247_6126_1_235 P) ec47247_6126_1_1006 ec47247_6126_1_1254 (ec47247_6126_1_2408 P ec47247_6126_1_228 ec47247_6126_1_869 (ec47247_6126_1_994 P) (ec47247_6126_1_2812 P)) (ec47247_6126_1_2781 P) (ec47247_6126_1_2730 P)))

omit hL in
theorem ec47247_6126_1_2882 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec47247_6126_1_100 ec47247_6126_1_739 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_1128 ec47247_6126_1_866) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2412 P ec47247_6126_1_739 ec47247_6126_1_100 ec47247_6126_1_1128 ec47247_6126_1_866 (ec47247_6126_1_2805 P) (ec47247_6126_1_2407 P (nat_lit 1) ec47247_6126_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 193331004)) (ec47247_6126_1_2828 P))

omit hL in
theorem ec47247_6126_1_2883 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_1128 ec47247_6126_1_866) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2882 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit hL in
theorem ec47247_6126_1_2884 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.mul (Nat.succ (nat_lit 959999)) ec47247_6126_1_1720) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2419 P ec47247_6126_1_1720 Bool.false (nat_lit 959999) (ec47247_6126_1_2418 P (ec47247_6126_1_235 P) (ec47247_6126_1_126 P) ec47247_6126_1_1239 ec47247_6126_1_919 (ec47247_6126_1_2408 P ec47247_6126_1_663 (ec47247_6126_1_235 P) (ec47247_6126_1_2211 P) (ec47247_6126_1_2771 P)) (ec47247_6126_1_2407 P ec47247_6126_1_12 (ec47247_6126_1_126 P) ec47247_6126_1_297 (ec47247_6126_1_2826 P)) (ec47247_6126_1_2746 P))

omit hL in
theorem ec47247_6126_1_2886 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (ec47247_6126_1_830 P) ec47247_6126_1_1327 → @LE.le.{0} Real Real.instLE (ec47247_6126_1_255 P) (ec47247_6126_1_830 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1603 ec47247_6126_1_1327) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2739 P (ec47247_6126_1_255 P) (ec47247_6126_1_830 P) ec47247_6126_1_1603 ec47247_6126_1_1327 (ec47247_6126_1_2734 P ec47247_6126_1_867 (ec47247_6126_1_255 P) (ec47247_6126_1_2686 P) (ec47247_6126_1_2837 P))

omit hL in
theorem ec47247_6126_1_2888 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_276 ec47247_6126_1_778 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_1027 ec47247_6126_1_1165) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2420 P ec47247_6126_1_276 ec47247_6126_1_778 ec47247_6126_1_1027 ec47247_6126_1_1165 (ec47247_6126_1_2422 P ec47247_6126_1_177 ec47247_6126_1_943 (nat_lit 69) (ec47247_6126_1_2408 P ec47247_6126_1_152 ec47247_6126_1_177 (ec47247_6126_1_697 P) (ec47247_6126_1_2820 P))) (ec47247_6126_1_2451 P (nat_lit 100) (ec47247_6126_1_2806 P))

omit hL in
theorem ec47247_6126_1_2889 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_1027 ec47247_6126_1_1165) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2888 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit hL in
theorem ec47247_6126_1_2894 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_2110 P) (ec47247_6126_1_2093 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2520 P) (Nat.add ec47247_6126_1_580 ec47247_6126_1_876) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2525 P (ec47247_6126_1_2110 P) (ec47247_6126_1_2093 P) ec47247_6126_1_580 ec47247_6126_1_876 (ec47247_6126_1_2522 P ec47247_6126_1_1 (ec47247_6126_1_2110 P) (ec47247_6126_1_1494 P) (ec47247_6126_1_2777 P)) (ec47247_6126_1_2523 P (ec47247_6126_1_1413 P) (ec47247_6126_1_1756 P) ec47247_6126_1_455 ec47247_6126_1_617 (ec47247_6126_1_2799 P) (ec47247_6126_1_2778 P))

omit hL in
theorem ec47247_6126_1_2896 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (ec47247_6126_1_2287 P) ec47247_6126_1_1649 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_255 P) (ec47247_6126_1_2287 P)) (Nat.add ec47247_6126_1_1610 ec47247_6126_1_1649) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2743 P (ec47247_6126_1_255 P) (ec47247_6126_1_2287 P) ec47247_6126_1_1610 ec47247_6126_1_1649 (ec47247_6126_1_2733 P ec47247_6126_1_867 (ec47247_6126_1_255 P) (ec47247_6126_1_2686 P) (ec47247_6126_1_2837 P))

omit hL in
theorem ec47247_6126_1_2898 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2520 P) (Nat.add ec47247_6126_1_580 ec47247_6126_1_876) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2894 P (ec47247_6126_1_2092 P)

omit hL in
theorem ec47247_6126_1_2901 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.mul (Nat.succ (nat_lit 5721599)) ec47247_6126_1_1648) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2419 P ec47247_6126_1_1648 Bool.false (nat_lit 5721599) (ec47247_6126_1_2883 P)

omit hL in
theorem ec47247_6126_1_2905 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.mul (Nat.succ (nat_lit 189878)) ec47247_6126_1_1722) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2419 P ec47247_6126_1_1722 Bool.true (nat_lit 189878) (ec47247_6126_1_2889 P)

omit hL in
theorem ec47247_6126_1_2906 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1836 P) (Nat.add ec47247_6126_1_1085 ec47247_6126_1_1397) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1860 P ec47247_6126_1_1085 ec47247_6126_1_1397 Bool.true Bool.false (ec47247_6126_1_1856 P ec47247_6126_1_1008 Bool.true (nat_lit 63) (ec47247_6126_1_1857 P ec47247_6126_1_372 ec47247_6126_1_163 ec47247_6126_1_588 ec47247_6126_1_707 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec47247_6126_1_1836 P) ec47247_6126_1_254 ec47247_6126_1_588 (ec47247_6126_1_1974 P (nat_lit 833) (ec47247_6126_1_2553 P))) (ec47247_6126_1_1858 P ec47247_6126_1_97 ec47247_6126_1_675 (nat_lit 512) (ec47247_6126_1_1842 P ec47247_6126_1_200 ec47247_6126_1_97 (ec47247_6126_1_1669 P) (ec47247_6126_1_1838 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 7428) ec47247_6126_1_203 ec47247_6126_1_948 (Nat.add ec47247_6126_1_865 ec47247_6126_1_900) ec47247_6126_1_372 ec47247_6126_1_163 (Nat.mul (nat_lit 833) ec47247_6126_1_356) (Nat.mul (nat_lit 512) ec47247_6126_1_465) (ec47247_6126_1_1191 ec47247_6126_1_177 ec47247_6126_1_356 (nat_lit 833) (ec47247_6126_1_1180 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7428)) ec47247_6126_1_2178)) (ec47247_6126_1_1191 ec47247_6126_1_97 ec47247_6126_1_465 (nat_lit 512) (ec47247_6126_1_1180 ec47247_6126_1_61 ec47247_6126_1_97 ec47247_6126_1_496 ec47247_6126_1_1984)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_6126_1_1174 ec47247_6126_1_865 ec47247_6126_1_900 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_6126_1_1174 ec47247_6126_1_192 ec47247_6126_1_254 ec47247_6126_1_624 ec47247_6126_1_479 (ec47247_6126_1_1191 ec47247_6126_1_103 ec47247_6126_1_581 (nat_lit 512) (ec47247_6126_1_1180 ec47247_6126_1_143 ec47247_6126_1_103 ec47247_6126_1_733 ec47247_6126_1_1167)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_6126_1_1174 ec47247_6126_1_177 ec47247_6126_1_340 (nat_lit 833) (ec47247_6126_1_1177 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7428)) ec47247_6126_1_2178)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 50700) ec47247_6126_1_248 ec47247_6126_1_1353 (Nat.add ec47247_6126_1_891 ec47247_6126_1_983) ec47247_6126_1_192 ec47247_6126_1_254 (Nat.mul (nat_lit 512) ec47247_6126_1_561) (Nat.mul (nat_lit 833) ec47247_6126_1_347) (ec47247_6126_1_1557 ec47247_6126_1_103 ec47247_6126_1_561 (nat_lit 512) (ec47247_6126_1_1548 ec47247_6126_1_116 ec47247_6126_1_103 ec47247_6126_1_1113 ec47247_6126_1_1528)) (ec47247_6126_1_1569 ec47247_6126_1_177 ec47247_6126_1_347 (nat_lit 833) (ec47247_6126_1_1514 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700)) ec47247_6126_1_2323)) (nat_lit 4) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_6126_1_1515 ec47247_6126_1_891 ec47247_6126_1_983 Bool.true Bool.false (ec47247_6126_1_1571 ec47247_6126_1_826 Bool.true (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_6126_1_1515 ec47247_6126_1_802 ec47247_6126_1_292 ec47247_6126_1_578 ec47247_6126_1_418 (ec47247_6126_1_1569 ec47247_6126_1_739 ec47247_6126_1_420 (nat_lit 10) (ec47247_6126_1_1514 ec47247_6126_1_20 ec47247_6126_1_739 ec47247_6126_1_475 ec47247_6126_1_2165)) (ec47247_6126_1_1557 ec47247_6126_1_177 ec47247_6126_1_346 (nat_lit 7) (ec47247_6126_1_1548 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700)) ec47247_6126_1_2323)) ec47247_6126_1_2704)) (ec47247_6126_1_1571 ec47247_6126_1_910 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec47247_6126_1_1515 ec47247_6126_1_174 ec47247_6126_1_796 ec47247_6126_1_618 ec47247_6126_1_564 (ec47247_6126_1_1569 ec47247_6126_1_103 ec47247_6126_1_555 (nat_lit 256) (ec47247_6126_1_1514 ec47247_6126_1_116 ec47247_6126_1_103 ec47247_6126_1_1113 ec47247_6126_1_1528)) (ec47247_6126_1_1557 ec47247_6126_1_739 ec47247_6126_1_445 (nat_lit 595) (ec47247_6126_1_1548 ec47247_6126_1_20 ec47247_6126_1_739 ec47247_6126_1_475 ec47247_6126_1_2165)) ec47247_6126_1_518))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_6126_1_1174 ec47247_6126_1_840 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_6126_1_1174 ec47247_6126_1_117 ec47247_6126_1_97 ec47247_6126_1_556 ec47247_6126_1_477 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec47247_6126_1_1174 ec47247_6126_1_103 ec47247_6126_1_556 (ec47247_6126_1_1177 ec47247_6126_1_143 ec47247_6126_1_103 ec47247_6126_1_733 ec47247_6126_1_1167)) (ec47247_6126_1_1177 ec47247_6126_1_61 ec47247_6126_1_97 ec47247_6126_1_496 ec47247_6126_1_1984) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 5)))))))) (ec47247_6126_1_1856 P ec47247_6126_1_1328 Bool.false (nat_lit 32767) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6126_1_1836 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_220 P) ec47247_6126_1_97) (ec47247_6126_1_1086 P) ec47247_6126_1_966 ec47247_6126_1_627 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_6126_1_1836 P) (ec47247_6126_1_220 P) ec47247_6126_1_97 ec47247_6126_1_553 ec47247_6126_1_674 (ec47247_6126_1_1845 P ec47247_6126_1_50 (ec47247_6126_1_220 P) ec47247_6126_1_437 (ec47247_6126_1_2460 P)) (ec47247_6126_1_1845 P ec47247_6126_1_200 ec47247_6126_1_97 (ec47247_6126_1_1669 P) (ec47247_6126_1_1838 P))) (ec47247_6126_1_1842 P ec47247_6126_1_137 (ec47247_6126_1_1086 P) (ec47247_6126_1_795 P) (ec47247_6126_1_2330 P)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec47247_6126_1_1043 P) (ec47247_6126_1_111 P) Bool.false (nat_lit 1) (nat_lit 5) (ec47247_6126_1_1501 P) (@Eq.refl.{1} Bool Bool.true)).2 (ec47247_6126_1_2765 P))))

omit hL in
theorem ec47247_6126_1_2907 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2351 P) (Nat.add ec47247_6126_1_633 ec47247_6126_1_1070) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2356 P ec47247_6126_1_633 ec47247_6126_1_1070 Bool.false Bool.false (ec47247_6126_1_2359 P (ec47247_6126_1_1756 P) (nat_lit 0) ec47247_6126_1_572 (ec47247_6126_1_2355 P) (ec47247_6126_1_2354 P ec47247_6126_1_140 (ec47247_6126_1_1756 P) (ec47247_6126_1_2248 P) (ec47247_6126_1_2353 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec47247_6126_1_140 (ec47247_6126_1_2117 P) ec47247_6126_1_980 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1756 P) (nat_lit 0) ec47247_6126_1_381 (ec47247_6126_1_2135 P) (ec47247_6126_1_2468 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec47247_6126_1_2213 P Bool.false Bool.false (ec47247_6126_1_2158 P Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_2132 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1413 P) (nat_lit 0) ec47247_6126_1_221 (ec47247_6126_1_2136 P) (ec47247_6126_1_2556 P) (ec47247_6126_1_1231 P))) (ec47247_6126_1_2761 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6126_1_2351 P) (ec47247_6126_1_2093 P) (ec47247_6126_1_2110 P) ec47247_6126_1_797 ec47247_6126_1_498 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_6126_1_2351 P) (ec47247_6126_1_1413 P) (ec47247_6126_1_1756 P) ec47247_6126_1_379 ec47247_6126_1_550 (ec47247_6126_1_2350 P (nat_lit 1) (ec47247_6126_1_1413 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec47247_6126_1_2714 P)) (ec47247_6126_1_2350 P ec47247_6126_1_140 (ec47247_6126_1_1756 P) (ec47247_6126_1_2248 P) (ec47247_6126_1_2353 P))) (ec47247_6126_1_2354 P ec47247_6126_1_13 (ec47247_6126_1_2110 P) (ec47247_6126_1_1513 P) (ec47247_6126_1_2660 P)) (ec47247_6126_1_2092 P))

omit hL in
theorem ec47247_6126_1_2915 :
    @LT.lt.{0} Real Real.instLT ec47247_6126_1_286 ec47247_6126_1_188 :=
  ec47247_6126_1_431 ec47247_6126_1_1271 (Nat.add ec47247_6126_1_989 ec47247_6126_1_1830) ec47247_6126_1_286 ec47247_6126_1_188 ec47247_6126_1_558 (Nat.mul (nat_lit 256) ec47247_6126_1_614) (ec47247_6126_1_1509 ec47247_6126_1_177 ec47247_6126_1_484 (nat_lit 3519) (ec47247_6126_1_1469 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec47247_6126_1_2383)) (ec47247_6126_1_1492 ec47247_6126_1_101 ec47247_6126_1_614 (nat_lit 256) (ec47247_6126_1_1475 ec47247_6126_1_109 ec47247_6126_1_101 ec47247_6126_1_734 ec47247_6126_1_2153)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) ec47247_6126_1_2873

omit hL in
theorem ec47247_6126_1_2916 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2693 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1844 P)) ec47247_6126_1_829 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2693 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_2140 P) (ec47247_6126_1_1844 P))) (Nat.add ec47247_6126_1_747 ec47247_6126_1_829) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2698 P (ec47247_6126_1_2140 P) (ec47247_6126_1_1844 P) ec47247_6126_1_747 ec47247_6126_1_829 (ec47247_6126_1_2694 P ec47247_6126_1_120 (ec47247_6126_1_2140 P) (ec47247_6126_1_2360 P) (ec47247_6126_1_2855 P))

omit hL in
theorem ec47247_6126_1_2917 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P) ec47247_6126_1_17 (ec47247_6126_1_1503 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2696 P ec47247_6126_1_17 (ec47247_6126_1_2303 P) (ec47247_6126_1_1503 P) (ec47247_6126_1_2864 P)

omit hL in
theorem ec47247_6126_1_2918 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_2303 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_622 ec47247_6126_1_17) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2694 P ec47247_6126_1_17 (ec47247_6126_1_2303 P) (ec47247_6126_1_1503 P) (ec47247_6126_1_2864 P)

omit hL in
theorem ec47247_6126_1_2919 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P)) (ec47247_6126_1_2303 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_622 ec47247_6126_1_17) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2695 P ec47247_6126_1_17 (ec47247_6126_1_2303 P) (ec47247_6126_1_1503 P) (ec47247_6126_1_2864 P)

omit hL in
theorem ec47247_6126_1_2925 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) ec47247_6126_1_1749 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_1689 ec47247_6126_1_1749) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2411 P ec47247_6126_1_1689 ec47247_6126_1_1749 Bool.false Bool.false (ec47247_6126_1_2901 P)

omit hL in
theorem ec47247_6126_1_2926 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P) ec47247_6126_1_844 (ec47247_6126_1_2613 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2735 P ec47247_6126_1_844 (ec47247_6126_1_2305 P) (ec47247_6126_1_2613 P) (ec47247_6126_1_2859 P)

omit hL in
theorem ec47247_6126_1_2927 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_2305 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1020 ec47247_6126_1_844) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2734 P ec47247_6126_1_844 (ec47247_6126_1_2305 P) (ec47247_6126_1_2613 P) (ec47247_6126_1_2859 P)

omit hL in
theorem ec47247_6126_1_2928 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (ec47247_6126_1_2305 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1020 ec47247_6126_1_844) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2733 P ec47247_6126_1_844 (ec47247_6126_1_2305 P) (ec47247_6126_1_2613 P) (ec47247_6126_1_2859 P)

omit hL in
theorem ec47247_6126_1_2937 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) ec47247_6126_1_2048 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_1744 ec47247_6126_1_2048) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2411 P ec47247_6126_1_1744 ec47247_6126_1_2048 Bool.true Bool.true (ec47247_6126_1_2905 P)

omit hL in
theorem ec47247_6126_1_2956 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1638 (Nat.add ec47247_6126_1_449 ec47247_6126_1_642) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_6126_1_1638 ec47247_6126_1_286 ec47247_6126_1_188 ec47247_6126_1_449 ec47247_6126_1_642 (ec47247_6126_1_1642 ec47247_6126_1_177 ec47247_6126_1_327 (nat_lit 3519) (ec47247_6126_1_1628 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec47247_6126_1_2344)) (ec47247_6126_1_1643 ec47247_6126_1_101 ec47247_6126_1_536 (nat_lit 256) (ec47247_6126_1_1636 ec47247_6126_1_108 ec47247_6126_1_101 ec47247_6126_1_1253 ec47247_6126_1_1624)) ec47247_6126_1_2915

omit hL in
theorem ec47247_6126_1_2964 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1638 ec47247_6126_1_899 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1638 (Nat.add ec47247_6126_1_863 ec47247_6126_1_899) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_6126_1_1638 ec47247_6126_1_863 ec47247_6126_1_899 Bool.true Bool.false ec47247_6126_1_2956

omit hL in
theorem ec47247_6126_1_2975 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P)) (ec47247_6126_1_1413 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_622 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2695 P (nat_lit 1) (ec47247_6126_1_1413 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 104)) (ec47247_6126_1_2917 P)

omit hL in
theorem ec47247_6126_1_2976 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1413 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_622 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2694 P (nat_lit 1) (ec47247_6126_1_1413 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 104)) (ec47247_6126_1_2917 P)

omit hL in
theorem ec47247_6126_1_2984 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2693 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec47247_6126_1_2303 P))) (Nat.mul (nat_lit 2) ec47247_6126_1_712) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2697 P (ec47247_6126_1_2303 P) ec47247_6126_1_712 (nat_lit 2) (ec47247_6126_1_2918 P)

omit hL in
theorem ec47247_6126_1_2989 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2693 P) (ec47247_6126_1_1756 P) ec47247_6126_1_785 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2693 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_2303 P) (ec47247_6126_1_1756 P)) (Nat.add ec47247_6126_1_709 ec47247_6126_1_785) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_6126_1_2693 P) (ec47247_6126_1_2303 P) (ec47247_6126_1_1756 P) ec47247_6126_1_709 ec47247_6126_1_785 (ec47247_6126_1_2919 P)

omit hL in
theorem ec47247_6126_1_2995 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_1911 ec47247_6126_1_1866) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2411 P ec47247_6126_1_1911 ec47247_6126_1_1866 Bool.false Bool.false (ec47247_6126_1_2419 P ec47247_6126_1_1889 Bool.false (nat_lit 953599) (ec47247_6126_1_2412 P ec47247_6126_1_187 ec47247_6126_1_91 ec47247_6126_1_1364 ec47247_6126_1_1304 (ec47247_6126_1_2422 P ec47247_6126_1_103 ec47247_6126_1_1342 (nat_lit 6) (ec47247_6126_1_2408 P ec47247_6126_1_752 ec47247_6126_1_103 (ec47247_6126_1_2297 P) (ec47247_6126_1_2669 P))) (ec47247_6126_1_2407 P ec47247_6126_1_703 ec47247_6126_1_91 (ec47247_6126_1_2259 P) (ec47247_6126_1_2759 P)) ec47247_6126_1_279)) (ec47247_6126_1_2419 P ec47247_6126_1_1831 Bool.false (nat_lit 22349) (ec47247_6126_1_2418 P ec47247_6126_1_780 ec47247_6126_1_174 ec47247_6126_1_1151 ec47247_6126_1_1394 (ec47247_6126_1_2422 P ec47247_6126_1_739 ec47247_6126_1_1128 (nat_lit 594) (ec47247_6126_1_2805 P)) (ec47247_6126_1_2421 P ec47247_6126_1_103 ec47247_6126_1_1348 (nat_lit 256) (ec47247_6126_1_2407 P ec47247_6126_1_752 ec47247_6126_1_103 (ec47247_6126_1_2297 P) (ec47247_6126_1_2669 P))) ec47247_6126_1_517))

omit hL in
theorem ec47247_6126_1_2998 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1638 (Nat.add ec47247_6126_1_863 ec47247_6126_1_899) (Bool.or Bool.true Bool.false) :=
  ec47247_6126_1_2964 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_6126_1_1638 ec47247_6126_1_839 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_6126_1_1638 ec47247_6126_1_101 ec47247_6126_1_869 ec47247_6126_1_557 ec47247_6126_1_491 (ec47247_6126_1_1628 ec47247_6126_1_108 ec47247_6126_1_101 ec47247_6126_1_1253 ec47247_6126_1_1624) (ec47247_6126_1_1636 ec47247_6126_1_34 ec47247_6126_1_869 ec47247_6126_1_442 ec47247_6126_1_2216) ec47247_6126_1_1441))

omit hL in
theorem ec47247_6126_1_3002 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec47247_6126_1_101 ec47247_6126_1_416 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_1734 ec47247_6126_1_1140) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2412 P ec47247_6126_1_416 ec47247_6126_1_101 ec47247_6126_1_1734 ec47247_6126_1_1140 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_6126_1_2400 P) ec47247_6126_1_160 ec47247_6126_1_91 ec47247_6126_1_906 ec47247_6126_1_1290 (ec47247_6126_1_2422 P ec47247_6126_1_100 ec47247_6126_1_864 (nat_lit 6) (ec47247_6126_1_2408 P (nat_lit 1) ec47247_6126_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 193331004)) (ec47247_6126_1_2828 P))) (ec47247_6126_1_2408 P ec47247_6126_1_703 ec47247_6126_1_91 (ec47247_6126_1_2259 P) (ec47247_6126_1_2759 P))) (ec47247_6126_1_2407 P ec47247_6126_1_568 ec47247_6126_1_101 (ec47247_6126_1_2023 P) (ec47247_6126_1_2788 P))

omit hL in
theorem ec47247_6126_1_3004 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_1734 ec47247_6126_1_1140) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3002 P ec47247_6126_1_514

omit hL in
theorem ec47247_6126_1_3005 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2693 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1641 P) (ec47247_6126_1_1844 P))) (Nat.add ec47247_6126_1_882 ec47247_6126_1_829) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2698 P (ec47247_6126_1_1641 P) (ec47247_6126_1_1844 P) ec47247_6126_1_882 ec47247_6126_1_829 (ec47247_6126_1_2694 P ec47247_6126_1_485 (ec47247_6126_1_1641 P) (ec47247_6126_1_2560 P) (ec47247_6126_1_2789 P)) (ec47247_6126_1_2842 P)

omit hL in
theorem ec47247_6126_1_3018 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_92 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_823 P) ec47247_6126_1_790) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_1067 ec47247_6126_1_1791) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2418 P (ec47247_6126_1_92 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_823 P) ec47247_6126_1_790) ec47247_6126_1_1067 ec47247_6126_1_1791 (ec47247_6126_1_2408 P ec47247_6126_1_332 (ec47247_6126_1_92 P) (ec47247_6126_1_1685 P) (ec47247_6126_1_2807 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_6126_1_2400 P) (ec47247_6126_1_823 P) ec47247_6126_1_790 ec47247_6126_1_1223 ec47247_6126_1_1157 (ec47247_6126_1_2407 P ec47247_6126_1_628 (ec47247_6126_1_823 P) (ec47247_6126_1_2113 P) (ec47247_6126_1_2782 P)) (ec47247_6126_1_2451 P (nat_lit 3) (ec47247_6126_1_2806 P)))

omit hL in
theorem ec47247_6126_1_3019 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) ec47247_6126_1_792 ec47247_6126_1_1162 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_2305 P) ec47247_6126_1_792) (Nat.add ec47247_6126_1_1588 ec47247_6126_1_1162) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2743 P (ec47247_6126_1_2305 P) ec47247_6126_1_792 ec47247_6126_1_1588 ec47247_6126_1_1162 (ec47247_6126_1_2928 P)

omit hL in
theorem ec47247_6126_1_3033 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (ec47247_6126_1_307 P (ec47247_6126_1_2287 P)) ec47247_6126_1_2079 → @Eq.{1} Real (ec47247_6126_1_2305 P) (ec47247_6126_1_307 P (ec47247_6126_1_2287 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1575 ec47247_6126_1_2079) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2740 P (ec47247_6126_1_2305 P) (ec47247_6126_1_307 P (ec47247_6126_1_2287 P)) ec47247_6126_1_1575 ec47247_6126_1_2079 (ec47247_6126_1_2927 P)

omit hL in
theorem ec47247_6126_1_3034 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.mul (Nat.succ (nat_lit 953599)) ec47247_6126_1_2014) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2419 P ec47247_6126_1_2014 Bool.false (nat_lit 953599) (ec47247_6126_1_3004 P)

omit hL in
theorem ec47247_6126_1_3039 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2693 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec47247_6126_1_1413 P))) (Nat.mul (nat_lit 2) ec47247_6126_1_657) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2697 P (ec47247_6126_1_1413 P) ec47247_6126_1_657 (nat_lit 2) (ec47247_6126_1_2976 P)

omit hL in
theorem ec47247_6126_1_3041 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (ec47247_6126_1_111 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1020 ec47247_6126_1_774) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2733 P ec47247_6126_1_774 (ec47247_6126_1_111 P) (ec47247_6126_1_2592 P) (ec47247_6126_1_2926 P)

omit hL in
theorem ec47247_6126_1_3042 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P) ec47247_6126_1_774 (ec47247_6126_1_2592 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2735 P ec47247_6126_1_774 (ec47247_6126_1_111 P) (ec47247_6126_1_2592 P) (ec47247_6126_1_2926 P)

omit hL in
theorem ec47247_6126_1_3045 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2351 P) (Nat.add ec47247_6126_1_470 ec47247_6126_1_1417) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2356 P ec47247_6126_1_470 ec47247_6126_1_1417 Bool.false Bool.false (ec47247_6126_1_2359 P (ec47247_6126_1_1413 P) (nat_lit 0) ec47247_6126_1_331 (ec47247_6126_1_2355 P) (ec47247_6126_1_2354 P (nat_lit 1) (ec47247_6126_1_1413 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec47247_6126_1_2714 P)) (ec47247_6126_1_1231 P)) (ec47247_6126_1_2907 P)

omit hL in
theorem ec47247_6126_1_3051 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_2287 P) ec47247_6126_1_117)) (Nat.add ec47247_6126_1_1654 ec47247_6126_1_1631) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_6126_1_2732 P) (ec47247_6126_1_2287 P) ec47247_6126_1_117 ec47247_6126_1_1654 ec47247_6126_1_1631 (ec47247_6126_1_2734 P ec47247_6126_1_950 (ec47247_6126_1_2287 P) (ec47247_6126_1_2703 P) (ec47247_6126_1_2736 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec47247_6126_1_2732 P) ec47247_6126_1_103 ec47247_6126_1_1631 (ec47247_6126_1_2733 P ec47247_6126_1_927 ec47247_6126_1_103 (ec47247_6126_1_2689 P) (ec47247_6126_1_2808 P)))

omit hL in
theorem ec47247_6126_1_3053 :
    @LT.lt.{0} Real Real.instLT ec47247_6126_1_286 ec47247_6126_1_902 :=
  ec47247_6126_1_339 ec47247_6126_1_1457 (Nat.add ec47247_6126_1_863 ec47247_6126_1_899) ec47247_6126_1_286 ec47247_6126_1_902 ec47247_6126_1_457 (Nat.mul (nat_lit 256) ec47247_6126_1_427) (ec47247_6126_1_1643 ec47247_6126_1_177 ec47247_6126_1_388 (nat_lit 3519) (ec47247_6126_1_1636 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec47247_6126_1_2344)) (ec47247_6126_1_1642 ec47247_6126_1_869 ec47247_6126_1_427 (nat_lit 256) (ec47247_6126_1_1628 ec47247_6126_1_34 ec47247_6126_1_869 ec47247_6126_1_442 ec47247_6126_1_2216)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec47247_6126_1_2998

omit hL in
theorem ec47247_6126_1_3065 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) ec47247_6126_1_2237 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_2032 ec47247_6126_1_2237) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2411 P ec47247_6126_1_2032 ec47247_6126_1_2237 Bool.false Bool.false (ec47247_6126_1_3034 P)

omit hL in
theorem ec47247_6126_1_3074 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1844 P) (ec47247_6126_1_1661 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_829 ec47247_6126_1_907) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2701 P (ec47247_6126_1_1844 P) (ec47247_6126_1_1661 P) ec47247_6126_1_829 ec47247_6126_1_907 (ec47247_6126_1_2842 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_2693 P) (ec47247_6126_1_1641 P) ec47247_6126_1_877 (nat_lit 2) (ec47247_6126_1_2695 P ec47247_6126_1_485 (ec47247_6126_1_1641 P) (ec47247_6126_1_2560 P) (ec47247_6126_1_2789 P)))

omit hL in
theorem ec47247_6126_1_3083 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2693 P) (ec47247_6126_1_2140 P) ec47247_6126_1_762 → @Eq.{1} Real (ec47247_6126_1_2140 P) (ec47247_6126_1_2159 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_1445 ec47247_6126_1_762) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2700 P (ec47247_6126_1_2159 P) (ec47247_6126_1_2140 P) ec47247_6126_1_1445 ec47247_6126_1_762 (ec47247_6126_1_3005 P)

omit hL in
theorem ec47247_6126_1_3088 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1413 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add (nat_lit 0) ec47247_6126_1_667) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_2693 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1413 P) (nat_lit 0) ec47247_6126_1_667 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_2693 P)) (ec47247_6126_1_2975 P)

omit hL in
theorem ec47247_6126_1_3090 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_1083 ec47247_6126_1_1811) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2411 P ec47247_6126_1_1083 ec47247_6126_1_1811 Bool.true Bool.false (ec47247_6126_1_2419 P ec47247_6126_1_1029 Bool.true (nat_lit 13101650) (ec47247_6126_1_2420 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 (nat_lit 0) ec47247_6126_1_953 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_2400 P)) (ec47247_6126_1_2407 P ec47247_6126_1_152 ec47247_6126_1_177 (ec47247_6126_1_697 P) (ec47247_6126_1_2820 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec47247_6126_1_2419 P ec47247_6126_1_1793 Bool.false (nat_lit 3199) (ec47247_6126_1_2412 P (ec47247_6126_1_247 P) (ec47247_6126_1_770 P) ec47247_6126_1_946 ec47247_6126_1_1382 (ec47247_6126_1_2422 P (ec47247_6126_1_126 P) ec47247_6126_1_911 (nat_lit 300) (ec47247_6126_1_2408 P ec47247_6126_1_12 (ec47247_6126_1_126 P) ec47247_6126_1_297 (ec47247_6126_1_2826 P))) (ec47247_6126_1_2407 P ec47247_6126_1_799 (ec47247_6126_1_770 P) (ec47247_6126_1_2329 P) (ec47247_6126_1_2401 P)) (ec47247_6126_1_601 P)))

omit hL in
theorem ec47247_6126_1_3091 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add (nat_lit 0) ec47247_6126_1_667) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3088 P (ec47247_6126_1_1776 P)

omit hL in
theorem ec47247_6126_1_3099 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2693 P) (ec47247_6126_1_1756 P) ec47247_6126_1_785 → @Eq.{1} Real (ec47247_6126_1_1756 P) (ec47247_6126_1_1452 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_717 ec47247_6126_1_785) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2700 P (ec47247_6126_1_1452 P) (ec47247_6126_1_1756 P) ec47247_6126_1_717 ec47247_6126_1_785 (ec47247_6126_1_3039 P)

omit hL in
theorem ec47247_6126_1_3106 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_255 P) (ec47247_6126_1_2287 P)) (Nat.add ec47247_6126_1_1610 ec47247_6126_1_1649) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2896 P (ec47247_6126_1_2733 P ec47247_6126_1_950 (ec47247_6126_1_2287 P) (ec47247_6126_1_2703 P) (ec47247_6126_1_2736 P))

omit hL in
theorem ec47247_6126_1_3108 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1666 P) (Nat.add ec47247_6126_1_449 ec47247_6126_1_539) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2671 P ec47247_6126_1_3053

omit hL in
theorem ec47247_6126_1_3115 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_829 ec47247_6126_1_907) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3074 P (ec47247_6126_1_215 P (ec47247_6126_1_1756 P) (ec47247_6126_1_1452 P) (ec47247_6126_1_1844 P) (ec47247_6126_1_1661 P) (ec47247_6126_1_1847 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec47247_6126_1_169 P) (nat_lit 2) (ec47247_6126_1_1413 P) (ec47247_6126_1_1641 P) (ec47247_6126_1_1651 P)) (ec47247_6126_1_2264 P))

omit hL in
theorem ec47247_6126_1_3119 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1666 P) ec47247_6126_1_892 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1666 P) (Nat.add ec47247_6126_1_842 ec47247_6126_1_892) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2053 P (ec47247_6126_1_3108 P)

omit hL in
theorem ec47247_6126_1_3151 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2498 P) (Nat.add ec47247_6126_1_587 ec47247_6126_1_1057) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2501 P ec47247_6126_1_587 ec47247_6126_1_1057 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_2498 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1756 P) (nat_lit 0) ec47247_6126_1_498 (ec47247_6126_1_2500 P) (ec47247_6126_1_2499 P ec47247_6126_1_13 (ec47247_6126_1_1756 P) (ec47247_6126_1_2123 P) (ec47247_6126_1_2731 P)) (ec47247_6126_1_2803 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6126_1_2498 P) (ec47247_6126_1_2273 P) (ec47247_6126_1_2286 P) ec47247_6126_1_741 ec47247_6126_1_572 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_6126_1_2498 P) (ec47247_6126_1_2110 P) (ec47247_6126_1_1756 P) ec47247_6126_1_379 ec47247_6126_1_487 (ec47247_6126_1_2495 P (nat_lit 1) (ec47247_6126_1_2110 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec47247_6126_1_2766 P)) (ec47247_6126_1_2495 P ec47247_6126_1_13 (ec47247_6126_1_1756 P) (ec47247_6126_1_2123 P) (ec47247_6126_1_2731 P))) (ec47247_6126_1_2499 P ec47247_6126_1_140 (ec47247_6126_1_2286 P) (ec47247_6126_1_2289 P) (ec47247_6126_1_2497 P)) (ec47247_6126_1_2271 P))

omit hL in
theorem ec47247_6126_1_3154 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P) ec47247_6126_1_745 (ec47247_6126_1_2567 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2735 P ec47247_6126_1_745 (ec47247_6126_1_806 P) (ec47247_6126_1_2567 P) (ec47247_6126_1_3042 P)

omit hL in
theorem ec47247_6126_1_3155 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_806 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1020 ec47247_6126_1_745) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2734 P ec47247_6126_1_745 (ec47247_6126_1_806 P) (ec47247_6126_1_2567 P) (ec47247_6126_1_3042 P)

omit hL in
theorem ec47247_6126_1_3160 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (ec47247_6126_1_1430 P) ec47247_6126_1_1139 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_2287 P) ec47247_6126_1_117) (ec47247_6126_1_1430 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_2088 ec47247_6126_1_1139) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2739 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_2287 P) ec47247_6126_1_117) (ec47247_6126_1_1430 P) ec47247_6126_1_2088 ec47247_6126_1_1139 (ec47247_6126_1_3051 P)

omit hL in
theorem ec47247_6126_1_3163 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.mul (Nat.succ (nat_lit 5)) ec47247_6126_1_693) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2702 P ec47247_6126_1_693 Bool.true (nat_lit 5) (ec47247_6126_1_3091 P)

omit hL in
theorem ec47247_6126_1_3172 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_2110 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2341 P) ec47247_6126_1_1630 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_2110 P) (nat_lit 0) ec47247_6126_1_487 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec47247_6126_1_2351 P)) (ec47247_6126_1_2350 P ec47247_6126_1_13 (ec47247_6126_1_2110 P) (ec47247_6126_1_1513 P) (ec47247_6126_1_2660 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec47247_6126_1_3045 P)

omit hL in
theorem ec47247_6126_1_3194 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_1756 P) (ec47247_6126_1_1844 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_775 ec47247_6126_1_851) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_2693 P) (ec47247_6126_1_1756 P) (ec47247_6126_1_1844 P) ec47247_6126_1_775 ec47247_6126_1_851 (ec47247_6126_1_2694 P ec47247_6126_1_231 (ec47247_6126_1_1756 P) (ec47247_6126_1_2492 P) (ec47247_6126_1_2841 P)) (ec47247_6126_1_2695 P ec47247_6126_1_315 (ec47247_6126_1_1844 P) (ec47247_6126_1_2534 P) (ec47247_6126_1_2821 P))

omit hL in
theorem ec47247_6126_1_3213 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) ec47247_6126_1_1422 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_765 ec47247_6126_1_1422) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2699 P ec47247_6126_1_765 ec47247_6126_1_1422 Bool.true Bool.false (ec47247_6126_1_3163 P)

omit hL in
theorem ec47247_6126_1_3223 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1666 P) (Nat.add ec47247_6126_1_842 ec47247_6126_1_892) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3119 P (ec47247_6126_1_2767 P)

omit hL in
theorem ec47247_6126_1_3225 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (ec47247_6126_1_835 P) ec47247_6126_1_1435 → @Eq.{1} Real (ec47247_6126_1_835 P) (ec47247_6126_1_806 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1464 ec47247_6126_1_1435) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2745 P (ec47247_6126_1_806 P) (ec47247_6126_1_835 P) ec47247_6126_1_1464 ec47247_6126_1_1435 (ec47247_6126_1_3155 P)

omit hL in
theorem ec47247_6126_1_3238 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (ec47247_6126_1_835 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1020 ec47247_6126_1_725) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2733 P ec47247_6126_1_725 (ec47247_6126_1_835 P) (ec47247_6126_1_2551 P) (ec47247_6126_1_3154 P)

omit hL in
theorem ec47247_6126_1_3239 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P) ec47247_6126_1_725 (ec47247_6126_1_2551 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2735 P ec47247_6126_1_725 (ec47247_6126_1_835 P) (ec47247_6126_1_2551 P) (ec47247_6126_1_3154 P)

omit hL in
theorem ec47247_6126_1_3240 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_835 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1020 ec47247_6126_1_725) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2734 P ec47247_6126_1_725 (ec47247_6126_1_835 P) (ec47247_6126_1_2551 P) (ec47247_6126_1_3154 P)

omit hL in
theorem ec47247_6126_1_3250 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 104) ec47247_6126_1_622 (Nat.add (Nat.add ec47247_6126_1_2244 ec47247_6126_1_2267) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec47247_6126_1_712) (ec47247_6126_1_649 ec47247_6126_1_541))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P)) (Nat.add ec47247_6126_1_2244 ec47247_6126_1_2267) s → @LE.le.{0} Real Real.instLE (ec47247_6126_1_2394 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec47247_6126_1_2303 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P) (Nat.add ec47247_6126_1_2244 ec47247_6126_1_2267) (ec47247_6126_1_2394 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec47247_6126_1_2303 P)) (ec47247_6126_1_649 ec47247_6126_1_541) (Nat.mul (nat_lit 2) ec47247_6126_1_712) (ec47247_6126_1_2695 P ec47247_6126_1_541 (ec47247_6126_1_2394 P) (ec47247_6126_1_2599 P) (ec47247_6126_1_2692 P)) (ec47247_6126_1_2984 P)

omit hL in
theorem ec47247_6126_1_3251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 104) ec47247_6126_1_622 (Nat.add (Nat.add ec47247_6126_1_2244 ec47247_6126_1_2267) (Nat.mul (Nat.succ (nat_lit 1)) (Nat.add (Nat.mul (nat_lit 2) ec47247_6126_1_712) (ec47247_6126_1_649 ec47247_6126_1_541))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P)) (Nat.add ec47247_6126_1_2244 ec47247_6126_1_2267) s → @LE.le.{0} Real Real.instLE (ec47247_6126_1_2394 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec47247_6126_1_2303 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3250 P (nat_lit 1)

omit hL in
theorem ec47247_6126_1_3252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P)) (Nat.add ec47247_6126_1_2244 ec47247_6126_1_2267) s → @LE.le.{0} Real Real.instLE (ec47247_6126_1_2394 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec47247_6126_1_2303 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3251 P (@Eq.refl.{1} Bool Bool.true)

omit hL in
theorem ec47247_6126_1_3253 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P)) (Nat.add ec47247_6126_1_2244 ec47247_6126_1_2267) Bool.true → @LE.le.{0} Real Real.instLE (ec47247_6126_1_2394 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec47247_6126_1_2303 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3252 P Bool.true

omit hL in
theorem ec47247_6126_1_3256 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2693 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_2140 P) (ec47247_6126_1_1844 P))) (Nat.add ec47247_6126_1_747 ec47247_6126_1_829) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2916 P (ec47247_6126_1_2842 P)

omit hL in
theorem ec47247_6126_1_3258 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_286 (ec47247_6126_1_335 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2664 P (ec47247_6126_1_3223 P)

omit hL in
theorem ec47247_6126_1_3281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1274 P) (Nat.add ec47247_6126_1_593 ec47247_6126_1_642) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2528 P (ec47247_6126_1_3258 P)

omit hL in
theorem ec47247_6126_1_3286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1274 P) ec47247_6126_1_858 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1274 P) (Nat.add ec47247_6126_1_930 ec47247_6126_1_858) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1933 P (ec47247_6126_1_3281 P)

omit hL in
theorem ec47247_6126_1_3306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (ec47247_6126_1_2395 P) ec47247_6126_1_1383 → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_835 P) (ec47247_6126_1_2395 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1429 ec47247_6126_1_1383) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2742 P (ec47247_6126_1_835 P) (ec47247_6126_1_2395 P) ec47247_6126_1_1429 ec47247_6126_1_1383 (ec47247_6126_1_3240 P)

omit hL in
theorem ec47247_6126_1_3307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2693 P) (ec47247_6126_1_2303 P) ec47247_6126_1_709 → @Eq.{1} Real (ec47247_6126_1_2303 P) (ec47247_6126_1_2311 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_1350 ec47247_6126_1_709) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2700 P (ec47247_6126_1_2311 P) (ec47247_6126_1_2303 P) ec47247_6126_1_1350 ec47247_6126_1_709 (ec47247_6126_1_3256 P)

omit hL in
theorem ec47247_6126_1_3312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2498 P) (Nat.add (nat_lit 0) ec47247_6126_1_331) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_2498 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_2110 P) (nat_lit 0) ec47247_6126_1_331 (ec47247_6126_1_2500 P) (ec47247_6126_1_2499 P (nat_lit 1) (ec47247_6126_1_2110 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec47247_6126_1_2766 P)) (ec47247_6126_1_3172 P)

omit hL in
theorem ec47247_6126_1_3313 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_766 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1020 ec47247_6126_1_672) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2734 P ec47247_6126_1_672 (ec47247_6126_1_766 P) (ec47247_6126_1_2544 P) (ec47247_6126_1_3239 P)

omit hL in
theorem ec47247_6126_1_3314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (ec47247_6126_1_766 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1020 ec47247_6126_1_672) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2733 P ec47247_6126_1_672 (ec47247_6126_1_766 P) (ec47247_6126_1_2544 P) (ec47247_6126_1_3239 P)

omit hL in
theorem ec47247_6126_1_3315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P) ec47247_6126_1_672 (ec47247_6126_1_2544 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2735 P ec47247_6126_1_672 (ec47247_6126_1_766 P) (ec47247_6126_1_2544 P) (ec47247_6126_1_3239 P)

omit hL in
theorem ec47247_6126_1_3326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2498 P) ec47247_6126_1_1366 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2498 P) (Nat.add ec47247_6126_1_470 ec47247_6126_1_1366) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2501 P ec47247_6126_1_470 ec47247_6126_1_1366 Bool.false Bool.true (ec47247_6126_1_3312 P)

omit hL in
theorem ec47247_6126_1_3330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2520 P) (Nat.add ec47247_6126_1_1349 ec47247_6126_1_1213) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2526 P ec47247_6126_1_1349 ec47247_6126_1_1213 Bool.false Bool.false (ec47247_6126_1_2525 P (ec47247_6126_1_2286 P) (ec47247_6126_1_2273 P) ec47247_6126_1_668 ec47247_6126_1_922 (ec47247_6126_1_2522 P ec47247_6126_1_250 (ec47247_6126_1_2286 P) (ec47247_6126_1_2342 P) (ec47247_6126_1_2519 P)) (ec47247_6126_1_2523 P (ec47247_6126_1_2110 P) (ec47247_6126_1_1756 P) ec47247_6126_1_559 ec47247_6126_1_617 (ec47247_6126_1_2521 P ec47247_6126_1_1 (ec47247_6126_1_2110 P) (ec47247_6126_1_1494 P) (ec47247_6126_1_2777 P)) (ec47247_6126_1_2778 P)) (ec47247_6126_1_2271 P)) (ec47247_6126_1_2898 P)

omit hL in
theorem ec47247_6126_1_3334 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1274 P) (Nat.add ec47247_6126_1_930 ec47247_6126_1_858) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3286 P (ec47247_6126_1_2762 P)

omit hL in
theorem ec47247_6126_1_3341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_1781 ec47247_6126_1_1750) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2877 P (ec47247_6126_1_2884 P)

omit hL in
theorem ec47247_6126_1_3342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_1689 ec47247_6126_1_1749) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2925 P (ec47247_6126_1_2419 P ec47247_6126_1_1718 Bool.false (nat_lit 953599) (ec47247_6126_1_2412 P ec47247_6126_1_101 ec47247_6126_1_869 ec47247_6126_1_1152 ec47247_6126_1_1000 (ec47247_6126_1_2408 P ec47247_6126_1_568 ec47247_6126_1_101 (ec47247_6126_1_2023 P) (ec47247_6126_1_2788 P)) (ec47247_6126_1_2407 P ec47247_6126_1_228 ec47247_6126_1_869 (ec47247_6126_1_994 P) (ec47247_6126_1_2812 P)) ec47247_6126_1_1441))

omit hL in
theorem ec47247_6126_1_3346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2693 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_2303 P) (ec47247_6126_1_1756 P)) (Nat.add ec47247_6126_1_709 ec47247_6126_1_785) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2989 P (ec47247_6126_1_2854 P)

omit hL in
theorem ec47247_6126_1_3352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec47247_6126_1_766 P))) (Nat.mul (nat_lit 8) ec47247_6126_1_1401) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2741 P (ec47247_6126_1_766 P) ec47247_6126_1_1401 (nat_lit 8) (ec47247_6126_1_3313 P)

omit hL in
theorem ec47247_6126_1_3358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_286 (ec47247_6126_1_194 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2588 P (ec47247_6126_1_3334 P)

omit hL in
theorem ec47247_6126_1_3362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) ec47247_6126_1_2266 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_2161 ec47247_6126_1_2266) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2411 P ec47247_6126_1_2161 ec47247_6126_1_2266 Bool.false Bool.false (ec47247_6126_1_3341 P)

omit hL in
theorem ec47247_6126_1_3364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_2395 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1020 ec47247_6126_1_625) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2734 P ec47247_6126_1_625 (ec47247_6126_1_2395 P) (ec47247_6126_1_2315 P) (ec47247_6126_1_3315 P)

omit hL in
theorem ec47247_6126_1_3365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P) ec47247_6126_1_625 (ec47247_6126_1_2315 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2735 P ec47247_6126_1_625 (ec47247_6126_1_2395 P) (ec47247_6126_1_2315 P) (ec47247_6126_1_3315 P)

omit hL in
theorem ec47247_6126_1_3366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (ec47247_6126_1_2395 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1020 ec47247_6126_1_625) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2733 P ec47247_6126_1_625 (ec47247_6126_1_2395 P) (ec47247_6126_1_2315 P) (ec47247_6126_1_3315 P)

omit hL in
theorem ec47247_6126_1_3378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1597 P) (Nat.add ec47247_6126_1_436 ec47247_6126_1_591) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2653 P (ec47247_6126_1_3358 P)

omit hL in
theorem ec47247_6126_1_3381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1597 P) (Nat.mul (Nat.succ (nat_lit 299)) ec47247_6126_1_849) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1821 P (ec47247_6126_1_3378 P)

omit hL in
theorem ec47247_6126_1_3386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1597 P) ec47247_6126_1_940 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1597 P) (Nat.add ec47247_6126_1_898 ec47247_6126_1_940) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2043 P (ec47247_6126_1_3381 P)

omit hL in
theorem ec47247_6126_1_3407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1597 P) (Nat.add ec47247_6126_1_898 ec47247_6126_1_940) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3386 P (ec47247_6126_1_2590 P)

omit hL in
theorem ec47247_6126_1_3408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1756 P) (ec47247_6126_1_1452 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_717 ec47247_6126_1_785) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3099 P (ec47247_6126_1_2854 P)

omit hL in
theorem ec47247_6126_1_3411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (ec47247_6126_1_830 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1020 ec47247_6126_1_548) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2733 P ec47247_6126_1_548 (ec47247_6126_1_830 P) (ec47247_6126_1_2256 P) (ec47247_6126_1_3365 P)

omit hL in
theorem ec47247_6126_1_3412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_830 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1020 ec47247_6126_1_548) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2734 P ec47247_6126_1_548 (ec47247_6126_1_830 P) (ec47247_6126_1_2256 P) (ec47247_6126_1_3365 P)

omit hL in
theorem ec47247_6126_1_3413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P) ec47247_6126_1_548 (ec47247_6126_1_2256 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2735 P ec47247_6126_1_548 (ec47247_6126_1_830 P) (ec47247_6126_1_2256 P) (ec47247_6126_1_3365 P)

omit hL in
theorem ec47247_6126_1_3414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_717 ec47247_6126_1_785) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3408 P (ec47247_6126_1_2264 P)

omit hL in
theorem ec47247_6126_1_3419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_2305 P) ec47247_6126_1_792) ec47247_6126_1_1916 → @LE.le.{0} Real Real.instLE (ec47247_6126_1_2395 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_2305 P) ec47247_6126_1_792) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1381 ec47247_6126_1_1916) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2739 P (ec47247_6126_1_2395 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_2305 P) ec47247_6126_1_792) ec47247_6126_1_1381 ec47247_6126_1_1916 (ec47247_6126_1_3364 P)

omit hL in
theorem ec47247_6126_1_3421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_291 (ec47247_6126_1_816 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2657 P (ec47247_6126_1_3407 P)

omit hL in
theorem ec47247_6126_1_3433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_2140 P) (ec47247_6126_1_2159 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_1445 ec47247_6126_1_762) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3083 P (ec47247_6126_1_2695 P ec47247_6126_1_120 (ec47247_6126_1_2140 P) (ec47247_6126_1_2360 P) (ec47247_6126_1_2855 P))

omit hL in
theorem ec47247_6126_1_3436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.mul (Nat.succ (nat_lit 2)) ec47247_6126_1_1238) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2702 P ec47247_6126_1_1238 Bool.false (nat_lit 2) (ec47247_6126_1_3414 P)

omit hL in
theorem ec47247_6126_1_3440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1564 P) (Nat.add ec47247_6126_1_451 ec47247_6126_1_610) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_1564 P) ec47247_6126_1_291 (ec47247_6126_1_816 P) ec47247_6126_1_451 ec47247_6126_1_610 (ec47247_6126_1_1595 P ec47247_6126_1_177 ec47247_6126_1_301 (nat_lit 263925) (ec47247_6126_1_1558 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212)) (ec47247_6126_1_2312 P))) (ec47247_6126_1_1583 P (ec47247_6126_1_770 P) ec47247_6126_1_563 (nat_lit 64) (ec47247_6126_1_1567 P ec47247_6126_1_125 (ec47247_6126_1_770 P) (ec47247_6126_1_728 P) (ec47247_6126_1_1568 P))) (ec47247_6126_1_3421 P)

omit hL in
theorem ec47247_6126_1_3441 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1564 P) ec47247_6126_1_894 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1564 P) (Nat.add ec47247_6126_1_875 ec47247_6126_1_894) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_1564 P) ec47247_6126_1_875 ec47247_6126_1_894 Bool.true Bool.false (ec47247_6126_1_3440 P)

omit hL in
theorem ec47247_6126_1_3443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (ec47247_6126_1_766 P) ec47247_6126_1_1412 → @Eq.{1} Real (ec47247_6126_1_830 P) (ec47247_6126_1_766 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1338 ec47247_6126_1_1412) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2740 P (ec47247_6126_1_830 P) (ec47247_6126_1_766 P) ec47247_6126_1_1338 ec47247_6126_1_1412 (ec47247_6126_1_3412 P)

omit hL in
theorem ec47247_6126_1_3444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P) ec47247_6126_1_462 (ec47247_6126_1_2229 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2735 P ec47247_6126_1_462 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_2229 P) (ec47247_6126_1_3413 P)

omit hL in
theorem ec47247_6126_1_3445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1020 ec47247_6126_1_462) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2733 P ec47247_6126_1_462 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_2229 P) (ec47247_6126_1_3413 P)

omit hL in
theorem ec47247_6126_1_3465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) ec47247_6126_1_1703 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_1322 ec47247_6126_1_1703) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2699 P ec47247_6126_1_1322 ec47247_6126_1_1703 Bool.false Bool.false (ec47247_6126_1_3436 P)

omit hL in
theorem ec47247_6126_1_3466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_1445 ec47247_6126_1_762) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3433 P (ec47247_6126_1_215 P (ec47247_6126_1_2110 P) (ec47247_6126_1_2093 P) (ec47247_6126_1_2140 P) (ec47247_6126_1_2159 P) (ec47247_6126_1_2143 P) (ec47247_6126_1_216 P (ec47247_6126_1_1413 P) (ec47247_6126_1_1756 P) (ec47247_6126_1_1641 P) (ec47247_6126_1_1844 P) (ec47247_6126_1_1651 P) (ec47247_6126_1_1847 P)) (ec47247_6126_1_2092 P))

omit hL in
theorem ec47247_6126_1_3471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_2394 P) (ec47247_6126_1_2385 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_914 ec47247_6126_1_1246) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2701 P (ec47247_6126_1_2394 P) (ec47247_6126_1_2385 P) ec47247_6126_1_914 ec47247_6126_1_1246 (ec47247_6126_1_2694 P ec47247_6126_1_541 (ec47247_6126_1_2394 P) (ec47247_6126_1_2599 P) (ec47247_6126_1_2692 P)) (ec47247_6126_1_3346 P)

omit hL in
theorem ec47247_6126_1_3481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_1744 ec47247_6126_1_2048) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2937 P (ec47247_6126_1_3090 P)

omit hL in
theorem ec47247_6126_1_3484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_914 ec47247_6126_1_1246) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3471 P (ec47247_6126_1_2386 P)

omit hL in
theorem ec47247_6126_1_3490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1043 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1020 ec47247_6126_1_390) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2734 P ec47247_6126_1_390 (ec47247_6126_1_1043 P) (ec47247_6126_1_2124 P) (ec47247_6126_1_3444 P)

omit hL in
theorem ec47247_6126_1_3492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P) ec47247_6126_1_390 (ec47247_6126_1_2124 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2735 P ec47247_6126_1_390 (ec47247_6126_1_1043 P) (ec47247_6126_1_2124 P) (ec47247_6126_1_3444 P)

omit hL in
theorem ec47247_6126_1_3495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1564 P) (Nat.add ec47247_6126_1_875 ec47247_6126_1_894) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3441 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_1564 P) ec47247_6126_1_827 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_1564 P) (ec47247_6126_1_770 P) (ec47247_6126_1_92 P) ec47247_6126_1_538 ec47247_6126_1_443 (ec47247_6126_1_1558 P ec47247_6126_1_125 (ec47247_6126_1_770 P) (ec47247_6126_1_728 P) (ec47247_6126_1_1568 P)) (ec47247_6126_1_1567 P ec47247_6126_1_77 (ec47247_6126_1_92 P) ec47247_6126_1_408 (ec47247_6126_1_2170 P)) (ec47247_6126_1_2751 P)))

omit hL in
theorem ec47247_6126_1_3496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.mul (Nat.succ (nat_lit 1)) ec47247_6126_1_1731) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2702 P ec47247_6126_1_1731 Bool.false (nat_lit 1) (ec47247_6126_1_3466 P)

omit hL in
theorem ec47247_6126_1_3498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_2032 ec47247_6126_1_2237) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3065 P (ec47247_6126_1_2995 P)

omit hL in
theorem ec47247_6126_1_3499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) ec47247_6126_1_2309 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_2251 ec47247_6126_1_2309) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2411 P ec47247_6126_1_2251 ec47247_6126_1_2309 Bool.true Bool.false (ec47247_6126_1_3481 P)

omit hL in
theorem ec47247_6126_1_3507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.mul (Nat.succ (nat_lit 1)) ec47247_6126_1_1726) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2702 P ec47247_6126_1_1726 Bool.false (nat_lit 1) (ec47247_6126_1_3484 P)

omit hL in
theorem ec47247_6126_1_3510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_291 (ec47247_6126_1_166 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_308 (ec47247_6126_1_1379 P) ec47247_6126_1_1495 ec47247_6126_1_291 (ec47247_6126_1_166 P) ec47247_6126_1_469 ec47247_6126_1_577 (ec47247_6126_1_1583 P ec47247_6126_1_177 ec47247_6126_1_296 (nat_lit 263925) (ec47247_6126_1_1567 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212)) (ec47247_6126_1_2312 P))) (ec47247_6126_1_1595 P (ec47247_6126_1_92 P) ec47247_6126_1_439 (nat_lit 64) (ec47247_6126_1_1558 P ec47247_6126_1_77 (ec47247_6126_1_92 P) ec47247_6126_1_408 (ec47247_6126_1_2170 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec47247_6126_1_3495 P)

omit hL in
theorem ec47247_6126_1_3514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec47247_6126_1_1043 P))) (Nat.mul (nat_lit 5) ec47247_6126_1_1242) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2741 P (ec47247_6126_1_1043 P) ec47247_6126_1_1242 (nat_lit 5) (ec47247_6126_1_3490 P)

omit hL in
theorem ec47247_6126_1_3515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) ec47247_6126_1_2442 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_2387 ec47247_6126_1_2442) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2411 P ec47247_6126_1_2387 ec47247_6126_1_2442 Bool.false Bool.false (ec47247_6126_1_3498 P)

omit hL in
theorem ec47247_6126_1_3518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P) ec47247_6126_1_242 (ec47247_6126_1_1910 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2735 P ec47247_6126_1_242 (ec47247_6126_1_1090 P) (ec47247_6126_1_1910 P) (ec47247_6126_1_3492 P)

omit hL in
theorem ec47247_6126_1_3520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) ec47247_6126_1_1471 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_1765 ec47247_6126_1_1471) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2699 P ec47247_6126_1_1765 ec47247_6126_1_1471 Bool.false Bool.false (ec47247_6126_1_3496 P)

omit hL in
theorem ec47247_6126_1_3524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec47247_6126_1_766 P))) (Nat.mul (nat_lit 8) ec47247_6126_1_1401) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (Nat.add (Nat.add ec47247_6126_1_2612 ec47247_6126_1_2688) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 8) ec47247_6126_1_1401) (ec47247_6126_1_1039 ec47247_6126_1_462))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (Nat.add ec47247_6126_1_2612 ec47247_6126_1_2688) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec47247_6126_1_766 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P) (Nat.add ec47247_6126_1_2612 ec47247_6126_1_2688) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec47247_6126_1_766 P)) (ec47247_6126_1_1039 ec47247_6126_1_462) (Nat.mul (nat_lit 8) ec47247_6126_1_1401) (ec47247_6126_1_3445 P)

omit hL in
theorem ec47247_6126_1_3528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1255 P) (Nat.add ec47247_6126_1_451 ec47247_6126_1_610) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_1255 P) ec47247_6126_1_291 (ec47247_6126_1_166 P) ec47247_6126_1_451 ec47247_6126_1_610 (ec47247_6126_1_1266 P ec47247_6126_1_177 ec47247_6126_1_301 (nat_lit 263925) (ec47247_6126_1_1260 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212)) (ec47247_6126_1_2223 P))) (ec47247_6126_1_1278 P (ec47247_6126_1_92 P) ec47247_6126_1_563 (nat_lit 64) (ec47247_6126_1_1247 P ec47247_6126_1_125 (ec47247_6126_1_92 P) (ec47247_6126_1_787 P) (ec47247_6126_1_1250 P))) (ec47247_6126_1_3510 P)

omit hL in
theorem ec47247_6126_1_3530 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1255 P) ec47247_6126_1_894 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1255 P) (Nat.add ec47247_6126_1_875 ec47247_6126_1_894) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_1255 P) ec47247_6126_1_875 ec47247_6126_1_894 Bool.true Bool.false (ec47247_6126_1_3528 P)

omit hL in
theorem ec47247_6126_1_3531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_2305 P) (ec47247_6126_1_307 P (ec47247_6126_1_2287 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1575 ec47247_6126_1_2079) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3033 P (ec47247_6126_1_3106 P)

omit hL in
theorem ec47247_6126_1_3532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_1843 ec47247_6126_1_2134) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2411 P ec47247_6126_1_1843 ec47247_6126_1_2134 Bool.false Bool.false (ec47247_6126_1_2419 P ec47247_6126_1_1822 Bool.false (nat_lit 3199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_6126_1_2400 P) (ec47247_6126_1_823 P) (ec47247_6126_1_386 P) ec47247_6126_1_1214 ec47247_6126_1_1287 (ec47247_6126_1_2408 P ec47247_6126_1_628 (ec47247_6126_1_823 P) (ec47247_6126_1_2113 P) (ec47247_6126_1_2782 P)) (ec47247_6126_1_2421 P (ec47247_6126_1_235 P) ec47247_6126_1_1254 (nat_lit 2) (ec47247_6126_1_2781 P)) (ec47247_6126_1_650 P))) (ec47247_6126_1_3342 P)

omit hL in
theorem ec47247_6126_1_3534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) ec47247_6126_1_2025 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_1743 ec47247_6126_1_2025) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2699 P ec47247_6126_1_1743 ec47247_6126_1_2025 Bool.false Bool.false (ec47247_6126_1_3507 P)

omit hL in
theorem ec47247_6126_1_3535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1255 P) (Nat.add ec47247_6126_1_875 ec47247_6126_1_894) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3530 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_1255 P) ec47247_6126_1_827 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6126_1_1255 P) (ec47247_6126_1_92 P) (ec47247_6126_1_220 P) ec47247_6126_1_538 ec47247_6126_1_443 (ec47247_6126_1_1260 P ec47247_6126_1_125 (ec47247_6126_1_92 P) (ec47247_6126_1_787 P) (ec47247_6126_1_1250 P)) (ec47247_6126_1_1247 P ec47247_6126_1_77 (ec47247_6126_1_220 P) ec47247_6126_1_408 (ec47247_6126_1_2030 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))))

omit hL in
theorem ec47247_6126_1_3540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2520 P) (Nat.add ec47247_6126_1_993 ec47247_6126_1_1833) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2526 P ec47247_6126_1_993 ec47247_6126_1_1833 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_2520 P) ec47247_6126_1_935 Bool.false (nat_lit 1) (ec47247_6126_1_2525 P (ec47247_6126_1_1756 P) (ec47247_6126_1_1452 P) ec47247_6126_1_603 ec47247_6126_1_592 (ec47247_6126_1_2522 P ec47247_6126_1_136 (ec47247_6126_1_1756 P) (ec47247_6126_1_2247 P) (ec47247_6126_1_2760 P)) (ec47247_6126_1_2524 P (ec47247_6126_1_1413 P) ec47247_6126_1_455 (nat_lit 2) (ec47247_6126_1_2799 P)) (ec47247_6126_1_2264 P))) (ec47247_6126_1_3330 P)

omit hL in
theorem ec47247_6126_1_3542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (ec47247_6126_1_111 P) ec47247_6126_1_1523 → @Eq.{1} Real (ec47247_6126_1_1091 P) (ec47247_6126_1_111 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1301 ec47247_6126_1_1523) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2740 P (ec47247_6126_1_1091 P) (ec47247_6126_1_111 P) ec47247_6126_1_1301 ec47247_6126_1_1523 (ec47247_6126_1_3514 P)

omit hL in
theorem ec47247_6126_1_3544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (ec47247_6126_1_1430 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1020 ec47247_6126_1_113) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2733 P ec47247_6126_1_113 (ec47247_6126_1_1430 P) ec47247_6126_1_1102 (ec47247_6126_1_3518 P)

omit hL in
theorem ec47247_6126_1_3545 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P) ec47247_6126_1_113 ec47247_6126_1_1102 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2735 P ec47247_6126_1_113 (ec47247_6126_1_1430 P) ec47247_6126_1_1102 (ec47247_6126_1_3518 P)

omit hL in
theorem ec47247_6126_1_3546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_291 (ec47247_6126_1_313 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_308 (ec47247_6126_1_1040 P) ec47247_6126_1_1495 ec47247_6126_1_291 (ec47247_6126_1_313 P) ec47247_6126_1_469 ec47247_6126_1_577 (ec47247_6126_1_1278 P ec47247_6126_1_177 ec47247_6126_1_296 (nat_lit 263925) (ec47247_6126_1_1247 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212)) (ec47247_6126_1_2223 P))) (ec47247_6126_1_1266 P (ec47247_6126_1_220 P) ec47247_6126_1_439 (nat_lit 64) (ec47247_6126_1_1260 P ec47247_6126_1_77 (ec47247_6126_1_220 P) ec47247_6126_1_408 (ec47247_6126_1_2030 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec47247_6126_1_3535 P)

omit hL in
theorem ec47247_6126_1_3565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_2303 P) (ec47247_6126_1_2311 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_1350 ec47247_6126_1_709) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3307 P (ec47247_6126_1_2919 P)

omit hL in
theorem ec47247_6126_1_3567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P) ec47247_6126_1_26 ec47247_6126_1_444 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2735 P ec47247_6126_1_26 ec47247_6126_1_739 ec47247_6126_1_444 (ec47247_6126_1_3545 P)

omit hL in
theorem ec47247_6126_1_3568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) ec47247_6126_1_739 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1020 ec47247_6126_1_26) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2733 P ec47247_6126_1_26 ec47247_6126_1_739 ec47247_6126_1_444 (ec47247_6126_1_3545 P)

omit hL in
theorem ec47247_6126_1_3569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1836 P) (Nat.add ec47247_6126_1_520 ec47247_6126_1_635) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1857 P ec47247_6126_1_291 (ec47247_6126_1_313 P) ec47247_6126_1_520 ec47247_6126_1_635 (ec47247_6126_1_1862 P ec47247_6126_1_177 ec47247_6126_1_489 (nat_lit 263925) (ec47247_6126_1_1845 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 540911616)) (ec47247_6126_1_2527 P))) (ec47247_6126_1_1858 P (ec47247_6126_1_220 P) ec47247_6126_1_529 (nat_lit 64) (ec47247_6126_1_1842 P ec47247_6126_1_50 (ec47247_6126_1_220 P) ec47247_6126_1_437 (ec47247_6126_1_2460 P))) (ec47247_6126_1_3546 P)

omit hL in
theorem ec47247_6126_1_3572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1836 P) (Nat.mul (Nat.succ (nat_lit 511)) ec47247_6126_1_909) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1856 P ec47247_6126_1_909 Bool.true (nat_lit 511) (ec47247_6126_1_3569 P)

omit hL in
theorem ec47247_6126_1_3573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1836 P) ec47247_6126_1_1825 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1836 P) (Nat.add ec47247_6126_1_990 ec47247_6126_1_1825) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1860 P ec47247_6126_1_990 ec47247_6126_1_1825 Bool.true Bool.true (ec47247_6126_1_3572 P)

omit hL in
theorem ec47247_6126_1_3589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_177) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1020 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2734 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1652828269004375827054000)) (ec47247_6126_1_3567 P)

omit hL in
theorem ec47247_6126_1_3590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) ec47247_6126_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1020 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2733 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1652828269004375827054000)) (ec47247_6126_1_3567 P)

omit hL in
theorem ec47247_6126_1_3591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec47247_6126_1_739) (Nat.mul (nat_lit 1) ec47247_6126_1_1111) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2753 P (nat_lit 1) (ec47247_6126_1_3568 P)

omit hL in
theorem ec47247_6126_1_3593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec47247_6126_1_739) (Nat.mul (nat_lit 595) ec47247_6126_1_1111) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2753 P (nat_lit 595) (ec47247_6126_1_3568 P)

omit hL in
theorem ec47247_6126_1_3599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_1350 ec47247_6126_1_709) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3565 P (ec47247_6126_1_215 P (ec47247_6126_1_2286 P) (ec47247_6126_1_2273 P) (ec47247_6126_1_2303 P) (ec47247_6126_1_2311 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec47247_6126_1_2303 P)) (ec47247_6126_1_216 P (ec47247_6126_1_2110 P) (ec47247_6126_1_1756 P) (ec47247_6126_1_2140 P) (ec47247_6126_1_1844 P) (ec47247_6126_1_2143 P) (ec47247_6126_1_1847 P)) (ec47247_6126_1_2271 P))

omit hL in
theorem ec47247_6126_1_3612 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec47247_6126_1_177)) (Nat.mul (nat_lit 18446744073709551616) ec47247_6126_1_1055) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2741 P ec47247_6126_1_177 ec47247_6126_1_1055 (nat_lit 18446744073709551616) (ec47247_6126_1_3589 P)

omit hL in
theorem ec47247_6126_1_3613 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec47247_6126_1_177) (Nat.mul (nat_lit 70) ec47247_6126_1_1065) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2744 P ec47247_6126_1_177 ec47247_6126_1_1065 (nat_lit 70) (ec47247_6126_1_3590 P)

omit hL in
theorem ec47247_6126_1_3620 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_255 P) (ec47247_6126_1_830 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1603 ec47247_6126_1_1327) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2886 P (ec47247_6126_1_3411 P)

omit hL in
theorem ec47247_6126_1_3623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1603 ec47247_6126_1_1327) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3620 P (ec47247_6126_1_2191 P)

omit hL in
theorem ec47247_6126_1_3625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.mul (Nat.succ (nat_lit 1)) ec47247_6126_1_1683) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2702 P ec47247_6126_1_1683 Bool.false (nat_lit 1) (ec47247_6126_1_3599 P)

omit hL in
theorem ec47247_6126_1_3640 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_835 P) (ec47247_6126_1_806 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1464 ec47247_6126_1_1435) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3225 P (ec47247_6126_1_3238 P)

omit hL in
theorem ec47247_6126_1_3641 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1464 ec47247_6126_1_1435) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3640 P (ec47247_6126_1_809 P)

omit hL in
theorem ec47247_6126_1_3642 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add (nat_lit 0) ec47247_6126_1_1065) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2742 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 (nat_lit 0) ec47247_6126_1_1065 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_2732 P)) (ec47247_6126_1_3590 P)

omit hL in
theorem ec47247_6126_1_3643 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add (nat_lit 0) ec47247_6126_1_1065) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3642 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hL in
theorem ec47247_6126_1_3644 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (ec47247_6126_1_1076 P) ec47247_6126_1_1242 → @LT.lt.{0} Real Real.instLT ec47247_6126_1_271 (ec47247_6126_1_1076 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1097 ec47247_6126_1_1242) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2742 P ec47247_6126_1_271 (ec47247_6126_1_1076 P) ec47247_6126_1_1097 ec47247_6126_1_1242 (ec47247_6126_1_3612 P)

omit hL in
theorem ec47247_6126_1_3651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.mul (Nat.succ (nat_lit 25599)) ec47247_6126_1_1983) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2737 P ec47247_6126_1_1983 Bool.false (nat_lit 25599) (ec47247_6126_1_3623 P)

omit hL in
theorem ec47247_6126_1_3656 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2498 P) (Nat.add ec47247_6126_1_470 ec47247_6126_1_1366) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3326 P (ec47247_6126_1_3151 P)

omit hL in
theorem ec47247_6126_1_3665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.mul (Nat.succ (nat_lit 25599)) ec47247_6126_1_1990) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2737 P ec47247_6126_1_1990 Bool.false (nat_lit 25599) (ec47247_6126_1_3641 P)

omit hL in
theorem ec47247_6126_1_3666 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.mul (Nat.succ (nat_lit 413207067251093956138829)) ec47247_6126_1_1099) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2737 P ec47247_6126_1_1099 Bool.true (nat_lit 413207067251093956138829) (ec47247_6126_1_3643 P)

omit hL in
theorem ec47247_6126_1_3668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (ec47247_6126_1_2286 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec47247_6126_1_1413 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 36) ec47247_6126_1_305 (ec47247_6126_1_2515 P) (Nat.add ec47247_6126_1_993 ec47247_6126_1_1833) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (ec47247_6126_1_2286 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec47247_6126_1_1413 P)) (Nat.mul (nat_lit 1) ec47247_6126_1_652) (Nat.mul (nat_lit 5) ec47247_6126_1_417) (ec47247_6126_1_2524 P (ec47247_6126_1_2286 P) ec47247_6126_1_652 (nat_lit 1) (ec47247_6126_1_2521 P ec47247_6126_1_250 (ec47247_6126_1_2286 P) (ec47247_6126_1_2342 P) (ec47247_6126_1_2519 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_2520 P) (ec47247_6126_1_1413 P) ec47247_6126_1_417 (nat_lit 5) (ec47247_6126_1_2522 P (nat_lit 1) (ec47247_6126_1_1413 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec47247_6126_1_2786 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec47247_6126_1_3540 P)

omit hL in
theorem ec47247_6126_1_3671 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) ec47247_6126_1_2193 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_2002 ec47247_6126_1_2193) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2738 P ec47247_6126_1_2002 ec47247_6126_1_2193 Bool.false Bool.false (ec47247_6126_1_3651 P)

omit hL in
theorem ec47247_6126_1_3691 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_2286 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_378 (ec47247_6126_1_2493 P) (ec47247_6126_1_512 ec47247_6126_1_1366) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_2286 P) (nat_lit 0) ec47247_6126_1_550 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec47247_6126_1_2498 P)) (ec47247_6126_1_2495 P ec47247_6126_1_140 (ec47247_6126_1_2286 P) (ec47247_6126_1_2289 P) (ec47247_6126_1_2497 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec47247_6126_1_3656 P)

omit hL in
theorem ec47247_6126_1_3692 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_2286 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_2286 P) (ec47247_6126_1_3691 P)

omit hL in
theorem ec47247_6126_1_3697 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec47247_6126_1_2286 P))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (nat_lit 5)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec47247_6126_1_1413 P))) → @LE.le.{0} Real Real.instLE (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_2286 P)) ec47247_6126_1_117) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_1413 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.ratioLe Bool.false Bool.false Bool.false (ec47247_6126_1_2286 P) (ec47247_6126_1_1413 P) (nat_lit 1) (nat_lit 5) ec47247_6126_1_117 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.chargeInv Bool.false (nat_lit 5) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true)) (ec47247_6126_1_3691 P)

omit hL in
theorem ec47247_6126_1_3702 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6126_1_169 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6126_1_2303 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_324 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_2286 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6126_1_2303 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec47247_6126_1_2301 P).1 (ec47247_6126_1_3692 P)

omit hL in
theorem ec47247_6126_1_3705 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_2303 P) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6126_1_169 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_343 P (ec47247_6126_1_2303 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_3702 P)

omit hL in
theorem ec47247_6126_1_3719 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_835 P) (ec47247_6126_1_2395 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1429 ec47247_6126_1_1383) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3306 P (ec47247_6126_1_3366 P)

omit hL in
theorem ec47247_6126_1_3726 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec47247_6126_1_174 ec47247_6126_1_796 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1659 ec47247_6126_1_1163) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2739 P ec47247_6126_1_174 ec47247_6126_1_796 ec47247_6126_1_1659 ec47247_6126_1_1163 (ec47247_6126_1_2741 P ec47247_6126_1_103 ec47247_6126_1_1633 (nat_lit 256) (ec47247_6126_1_2734 P ec47247_6126_1_927 ec47247_6126_1_103 (ec47247_6126_1_2689 P) (ec47247_6126_1_2808 P))) (ec47247_6126_1_3593 P)

omit hL in
theorem ec47247_6126_1_3727 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1659 ec47247_6126_1_1163) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3726 P ec47247_6126_1_518

omit hL in
theorem ec47247_6126_1_3729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1836 P) (Nat.add ec47247_6126_1_990 ec47247_6126_1_1825) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3573 P (ec47247_6126_1_2906 P)

omit hL in
theorem ec47247_6126_1_3740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1091 P) (ec47247_6126_1_111 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1301 ec47247_6126_1_1523) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3542 P (ec47247_6126_1_3041 P)

omit hL in
theorem ec47247_6126_1_3741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_1765 ec47247_6126_1_1471) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3520 P (ec47247_6126_1_3115 P)

omit hL in
theorem ec47247_6126_1_3742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1301 ec47247_6126_1_1523) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3740 P (ec47247_6126_1_1917 P)

omit hL in
theorem ec47247_6126_1_3743 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.mul (Nat.succ (nat_lit 99)) ec47247_6126_1_1957) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2737 P ec47247_6126_1_1957 Bool.false (nat_lit 99) (ec47247_6126_1_3727 P)

omit hL in
theorem ec47247_6126_1_3746 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_285 (ec47247_6126_1_1131 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 540911616) ec47247_6126_1_385 (ec47247_6126_1_1771 P) (Nat.add ec47247_6126_1_990 ec47247_6126_1_1825) ec47247_6126_1_285 (ec47247_6126_1_1131 P) (Nat.mul (nat_lit 2110567) ec47247_6126_1_499) (Nat.mul (nat_lit 512) ec47247_6126_1_613) (ec47247_6126_1_1974 P (nat_lit 2110567) (ec47247_6126_1_2553 P)) (ec47247_6126_1_1862 P (ec47247_6126_1_1086 P) ec47247_6126_1_613 (nat_lit 512) (ec47247_6126_1_1845 P ec47247_6126_1_137 (ec47247_6126_1_1086 P) (ec47247_6126_1_795 P) (ec47247_6126_1_2330 P))) (nat_lit 63) (@Eq.refl.{1} Bool Bool.true) (ec47247_6126_1_3729 P)

omit hL in
theorem ec47247_6126_1_3749 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) ec47247_6126_1_1738 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_2107 ec47247_6126_1_1738) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2699 P ec47247_6126_1_2107 ec47247_6126_1_1738 Bool.false Bool.true (ec47247_6126_1_3741 P)

omit hL in
theorem ec47247_6126_1_3753 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_830 P) (ec47247_6126_1_766 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1338 ec47247_6126_1_1412) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3443 P (ec47247_6126_1_3314 P)

omit hL in
theorem ec47247_6126_1_3754 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1338 ec47247_6126_1_1412) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3753 P (ec47247_6126_1_810 P)

omit hL in
theorem ec47247_6126_1_3755 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.mul (Nat.succ (nat_lit 15999)) ec47247_6126_1_1948) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2737 P ec47247_6126_1_1948 Bool.false (nat_lit 15999) (ec47247_6126_1_3742 P)

omit hL in
theorem ec47247_6126_1_3759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_2287 P) ec47247_6126_1_117) (ec47247_6126_1_1430 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_2088 ec47247_6126_1_1139) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3160 P (ec47247_6126_1_3544 P)

omit hL in
theorem ec47247_6126_1_3760 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1936 P) (Nat.add ec47247_6126_1_448 ec47247_6126_1_562) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1946 P ec47247_6126_1_285 (ec47247_6126_1_1131 P) ec47247_6126_1_448 ec47247_6126_1_562 (ec47247_6126_1_1947 P ec47247_6126_1_177 ec47247_6126_1_365 (nat_lit 2110567) (ec47247_6126_1_1938 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 553406695424)) (ec47247_6126_1_2490 P))) (ec47247_6126_1_1945 P (ec47247_6126_1_1086 P) ec47247_6126_1_460 (nat_lit 512) (ec47247_6126_1_1937 P ec47247_6126_1_45 (ec47247_6126_1_1086 P) ec47247_6126_1_424 (ec47247_6126_1_2364 P))) (ec47247_6126_1_3746 P)

omit hL in
theorem ec47247_6126_1_3761 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1977 P) (Nat.add ec47247_6126_1_575 ec47247_6126_1_711) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1982 P ec47247_6126_1_285 (ec47247_6126_1_1131 P) ec47247_6126_1_575 ec47247_6126_1_711 (ec47247_6126_1_1989 P ec47247_6126_1_177 ec47247_6126_1_433 (nat_lit 2110567) (ec47247_6126_1_1978 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 85774360)) (ec47247_6126_1_2548 P))) (ec47247_6126_1_1985 P (ec47247_6126_1_1086 P) ec47247_6126_1_681 (nat_lit 512) (ec47247_6126_1_1973 P ec47247_6126_1_193 (ec47247_6126_1_1086 P) ec47247_6126_1_1420 (ec47247_6126_1_1972 P))) (ec47247_6126_1_3746 P)

omit hL in
theorem ec47247_6126_1_3762 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_2305 P) ec47247_6126_1_792) (Nat.add ec47247_6126_1_1588 ec47247_6126_1_1162) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3019 P (ec47247_6126_1_3591 P)

omit hL in
theorem ec47247_6126_1_3763 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1936 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec47247_6126_1_831) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1941 P ec47247_6126_1_831 Bool.true (nat_lit 65535) (ec47247_6126_1_3760 P)

omit hL in
theorem ec47247_6126_1_3764 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1977 P) (Nat.mul (Nat.succ (nat_lit 9)) ec47247_6126_1_998) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1987 P ec47247_6126_1_998 Bool.true (nat_lit 9) (ec47247_6126_1_3761 P)

omit hL in
theorem ec47247_6126_1_3765 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1936 P) ec47247_6126_1_1230 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1936 P) (Nat.add ec47247_6126_1_890 ec47247_6126_1_1230) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_1936 P) ec47247_6126_1_890 ec47247_6126_1_1230 Bool.true Bool.true (ec47247_6126_1_3763 P)

omit hL in
theorem ec47247_6126_1_3768 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1977 P) ec47247_6126_1_648 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1977 P) (Nat.add ec47247_6126_1_1087 ec47247_6126_1_648) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1986 P ec47247_6126_1_1087 ec47247_6126_1_648 Bool.true Bool.true (ec47247_6126_1_3764 P)

omit hL in
theorem ec47247_6126_1_3773 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.mul (Nat.succ (nat_lit 25599)) ec47247_6126_1_1920) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2737 P ec47247_6126_1_1920 Bool.false (nat_lit 25599) (ec47247_6126_1_3754 P)

omit hL in
theorem ec47247_6126_1_3776 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) ec47247_6126_1_1979 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1966 ec47247_6126_1_1979) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2738 P ec47247_6126_1_1966 ec47247_6126_1_1979 Bool.false Bool.false (ec47247_6126_1_3755 P)

omit hL in
theorem ec47247_6126_1_3778 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1977 P) (Nat.add ec47247_6126_1_1087 ec47247_6126_1_648) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3768 P (ec47247_6126_1_1987 P ec47247_6126_1_560 Bool.true (nat_lit 20876293) (ec47247_6126_1_1982 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 (nat_lit 0) ec47247_6126_1_483 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_1977 P)) (ec47247_6126_1_2608 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit hL in
theorem ec47247_6126_1_3781 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) ec47247_6126_1_2000 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1939 ec47247_6126_1_2000) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2738 P ec47247_6126_1_1939 ec47247_6126_1_2000 Bool.false Bool.false (ec47247_6126_1_3773 P)

omit hL in
theorem ec47247_6126_1_3786 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (Nat.add (Nat.add ec47247_6126_1_2612 ec47247_6126_1_2688) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 8) ec47247_6126_1_1401) (ec47247_6126_1_1039 ec47247_6126_1_462))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (Nat.add ec47247_6126_1_2612 ec47247_6126_1_2688) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec47247_6126_1_766 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3524 P (ec47247_6126_1_3352 P)

omit hL in
theorem ec47247_6126_1_3787 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (Nat.add (Nat.add ec47247_6126_1_2612 ec47247_6126_1_2688) (Nat.mul (Nat.succ (nat_lit 3199)) (Nat.add (Nat.mul (nat_lit 8) ec47247_6126_1_1401) (ec47247_6126_1_1039 ec47247_6126_1_462))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (Nat.add ec47247_6126_1_2612 ec47247_6126_1_2688) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec47247_6126_1_766 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3786 P (nat_lit 3199)

omit hL in
theorem ec47247_6126_1_3788 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (Nat.add ec47247_6126_1_2612 ec47247_6126_1_2688) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec47247_6126_1_766 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3787 P (@Eq.refl.{1} Bool Bool.true)

omit hL in
theorem ec47247_6126_1_3789 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (Nat.add ec47247_6126_1_2612 ec47247_6126_1_2688) Bool.true → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec47247_6126_1_766 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3788 P Bool.true

omit hL in
theorem ec47247_6126_1_3797 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1977 P) (Nat.add ec47247_6126_1_1427 ec47247_6126_1_1448) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1986 P ec47247_6126_1_1427 ec47247_6126_1_1448 Bool.true Bool.true (ec47247_6126_1_1986 P ec47247_6126_1_686 ec47247_6126_1_1033 Bool.false Bool.true (ec47247_6126_1_1987 P ec47247_6126_1_611 Bool.false (nat_lit 5119) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_1977 P) ec47247_6126_1_266 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_570 (nat_lit 0) (ec47247_6126_1_1978 P ec47247_6126_1_40 ec47247_6126_1_266 ec47247_6126_1_474 (ec47247_6126_1_2507 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec47247_6126_1_1977 P)) ec47247_6126_1_509)) (ec47247_6126_1_1987 P ec47247_6126_1_949 Bool.true (nat_lit 32767) (ec47247_6126_1_1982 P ec47247_6126_1_802 ec47247_6126_1_292 ec47247_6126_1_666 ec47247_6126_1_576 (ec47247_6126_1_1989 P ec47247_6126_1_739 ec47247_6126_1_629 (nat_lit 10) (ec47247_6126_1_1978 P ec47247_6126_1_132 ec47247_6126_1_739 ec47247_6126_1_821 (ec47247_6126_1_2388 P))) (ec47247_6126_1_1985 P ec47247_6126_1_177 ec47247_6126_1_483 (nat_lit 7) (ec47247_6126_1_2608 P)) ec47247_6126_1_2704))) (ec47247_6126_1_3778 P)

omit hL in
theorem ec47247_6126_1_3800 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1936 P) (Nat.add ec47247_6126_1_890 ec47247_6126_1_1230) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3765 P (ec47247_6126_1_1941 P ec47247_6126_1_1150 Bool.true (nat_lit 511) (ec47247_6126_1_1946 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_6126_1_1086 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1076 P) ec47247_6126_1_268) ec47247_6126_1_590 ec47247_6126_1_848 (ec47247_6126_1_1947 P (ec47247_6126_1_1086 P) ec47247_6126_1_463 (nat_lit 65536) (ec47247_6126_1_1938 P ec47247_6126_1_45 (ec47247_6126_1_1086 P) ec47247_6126_1_424 (ec47247_6126_1_2364 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_6126_1_1936 P) (ec47247_6126_1_1076 P) ec47247_6126_1_268 ec47247_6126_1_525 ec47247_6126_1_441 (ec47247_6126_1_1938 P ec47247_6126_1_122 (ec47247_6126_1_1043 P) (ec47247_6126_1_1425 P) (ec47247_6126_1_1935 P)) (ec47247_6126_1_2027 P (nat_lit 1048576) (ec47247_6126_1_2540 P))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec47247_6126_1_1043 P)).2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec47247_6126_1_1043 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 24) ec47247_6126_1_145 (ec47247_6126_1_1376 P) (Nat.add ec47247_6126_1_493 ec47247_6126_1_705) (ec47247_6126_1_1043 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_178 (nat_lit 1)) (nat_lit 0) (ec47247_6126_1_1490 P (nat_lit 1) (ec47247_6126_1_1043 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec47247_6126_1_2164 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_1502 P)) (nat_lit 4) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_1502 P) ec47247_6126_1_493 ec47247_6126_1_705 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_1502 P) (ec47247_6126_1_111 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_345 (nat_lit 0) (ec47247_6126_1_1510 P ec47247_6126_1_49 (ec47247_6126_1_111 P) (ec47247_6126_1_1146 P) (ec47247_6126_1_1493 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec47247_6126_1_1502 P)) (ec47247_6126_1_2765 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_6126_1_1502 P) (ec47247_6126_1_1091 P) (ec47247_6126_1_111 P) ec47247_6126_1_383 ec47247_6126_1_303 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_1502 P) (ec47247_6126_1_1043 P) ec47247_6126_1_201 (nat_lit 5) (ec47247_6126_1_1510 P (nat_lit 1) (ec47247_6126_1_1043 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec47247_6126_1_2164 P))) (ec47247_6126_1_1490 P ec47247_6126_1_49 (ec47247_6126_1_111 P) (ec47247_6126_1_1146 P) (ec47247_6126_1_1493 P)) (ec47247_6126_1_1917 P))))))))

omit hL in
theorem ec47247_6126_1_3806 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1043 P) ec47247_6126_1_338 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 553406695424) ec47247_6126_1_234 (ec47247_6126_1_1868 P) (Nat.add ec47247_6126_1_890 ec47247_6126_1_1230) (ec47247_6126_1_1043 P) ec47247_6126_1_338 (ec47247_6126_1_261 ec47247_6126_1_122) ec47247_6126_1_480 (ec47247_6126_1_1937 P ec47247_6126_1_122 (ec47247_6126_1_1043 P) (ec47247_6126_1_1425 P) (ec47247_6126_1_1935 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec47247_6126_1_1936 P) ec47247_6126_1_269 ec47247_6126_1_480 (ec47247_6126_1_2027 P (nat_lit 269104000) (ec47247_6126_1_2540 P))) (nat_lit 511) (@Eq.refl.{1} Bool Bool.true) (ec47247_6126_1_3800 P)

omit hL in
theorem ec47247_6126_1_3807 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_995 (ec47247_6126_1_1086 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 85774360) ec47247_6126_1_348 (ec47247_6126_1_1909 P) (Nat.add ec47247_6126_1_1427 ec47247_6126_1_1448) ec47247_6126_1_995 (ec47247_6126_1_1086 P) (Nat.add ec47247_6126_1_549 ec47247_6126_1_656) (ec47247_6126_1_398 ec47247_6126_1_193) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_6126_1_1977 P) ec47247_6126_1_266 ec47247_6126_1_801 ec47247_6126_1_549 ec47247_6126_1_656 (ec47247_6126_1_1973 P ec47247_6126_1_40 ec47247_6126_1_266 ec47247_6126_1_474 (ec47247_6126_1_2507 P)) (ec47247_6126_1_1985 P ec47247_6126_1_739 ec47247_6126_1_608 (nat_lit 64) (ec47247_6126_1_1973 P ec47247_6126_1_132 ec47247_6126_1_739 ec47247_6126_1_821 (ec47247_6126_1_2388 P)))) (ec47247_6126_1_1978 P ec47247_6126_1_193 (ec47247_6126_1_1086 P) ec47247_6126_1_1420 (ec47247_6126_1_1972 P)) (nat_lit 5119) (@Eq.refl.{1} Bool Bool.true) (ec47247_6126_1_3797 P)

omit hL in
theorem ec47247_6126_1_3809 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1521 P) (Nat.add ec47247_6126_1_322 ec47247_6126_1_302) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1554 P (ec47247_6126_1_1043 P) ec47247_6126_1_338 ec47247_6126_1_322 ec47247_6126_1_302 (ec47247_6126_1_1544 P ec47247_6126_1_57 (ec47247_6126_1_1043 P) ec47247_6126_1_429 (ec47247_6126_1_1541 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_1521 P) ec47247_6126_1_177 ec47247_6126_1_195 (nat_lit 269104000) (ec47247_6126_1_1544 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076416004)) (ec47247_6126_1_2169 P))) (ec47247_6126_1_3806 P)

omit hL in
theorem ec47247_6126_1_3810 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1521 P) ec47247_6126_1_504 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1521 P) (Nat.add ec47247_6126_1_700 ec47247_6126_1_504) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_1521 P) ec47247_6126_1_700 ec47247_6126_1_504 Bool.true Bool.true (ec47247_6126_1_3809 P)

omit hL in
theorem ec47247_6126_1_3813 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1521 P) (Nat.add ec47247_6126_1_700 ec47247_6126_1_504) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3810 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_1521 P) ec47247_6126_1_353 Bool.true (nat_lit 269103999) (ec47247_6126_1_1554 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 (nat_lit 0) ec47247_6126_1_227 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_1521 P)) (ec47247_6126_1_1553 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076416004)) (ec47247_6126_1_2169 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit hL in
theorem ec47247_6126_1_3814 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1076 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076416004) ec47247_6126_1_128 (ec47247_6126_1_1399 P) (Nat.add ec47247_6126_1_700 ec47247_6126_1_504) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1076 P) (nat_lit 0) ec47247_6126_1_349 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec47247_6126_1_1521 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec47247_6126_1_1521 P) (ec47247_6126_1_1043 P) ec47247_6126_1_349 (ec47247_6126_1_1553 P ec47247_6126_1_57 (ec47247_6126_1_1043 P) ec47247_6126_1_429 (ec47247_6126_1_1541 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec47247_6126_1_3813 P)

omit hL in
theorem ec47247_6126_1_3815 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (ec47247_6126_1_1043 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec47247_6126_1_177)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec47247_6126_1_1043 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec47247_6126_1_177) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.true Bool.false (nat_lit 0) (nat_lit 64) (ec47247_6126_1_1043 P) ec47247_6126_1_177 (ec47247_6126_1_3814 P)

omit hL in
theorem ec47247_6126_1_3817 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_995 (ec47247_6126_1_1086 P) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6126_1_1076 P) ec47247_6126_1_271 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6126_1_1076 P) ec47247_6126_1_271) (ec47247_6126_1_1086 P) ec47247_6126_1_995 (ec47247_6126_1_3815 P)

omit hL in
theorem ec47247_6126_1_3822 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_2251 ec47247_6126_1_2309) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3499 P (ec47247_6126_1_3532 P)

omit hL in
theorem ec47247_6126_1_3830 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) ec47247_6126_1_2586 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add ec47247_6126_1_2472 ec47247_6126_1_2586) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2411 P ec47247_6126_1_2472 ec47247_6126_1_2586 Bool.true Bool.false (ec47247_6126_1_3822 P)

omit hL in
theorem ec47247_6126_1_3839 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_1322 ec47247_6126_1_1703) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3465 P (ec47247_6126_1_3625 P)

omit hL in
theorem ec47247_6126_1_3849 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_271 (ec47247_6126_1_1076 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1097 ec47247_6126_1_1242) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3644 P (ec47247_6126_1_3490 P)

omit hL in
theorem ec47247_6126_1_3874 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_2395 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_2305 P) ec47247_6126_1_792) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1381 ec47247_6126_1_1916) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3419 P (ec47247_6126_1_3762 P)

omit hL in
theorem ec47247_6126_1_3886 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_2286 P)) ec47247_6126_1_117) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_1413 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3697 P (ec47247_6126_1_3668 P)

omit hL in
theorem ec47247_6126_1_3906 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1939 ec47247_6126_1_2000) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3781 P (ec47247_6126_1_3665 P)

omit hL in
theorem ec47247_6126_1_3914 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_1743 ec47247_6126_1_2025) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3534 P (ec47247_6126_1_3839 P)

omit hL in
theorem ec47247_6126_1_3916 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1966 ec47247_6126_1_1979) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3776 P (ec47247_6126_1_3743 P)

omit hL in
theorem ec47247_6126_1_3917 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) ec47247_6126_1_2267 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2693 P) (Nat.add ec47247_6126_1_2244 ec47247_6126_1_2267) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2699 P ec47247_6126_1_2244 ec47247_6126_1_2267 Bool.false Bool.true (ec47247_6126_1_3914 P)

omit hL in
theorem ec47247_6126_1_3918 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) ec47247_6126_1_2241 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_2279 ec47247_6126_1_2241) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2738 P ec47247_6126_1_2279 ec47247_6126_1_2241 Bool.false Bool.true (ec47247_6126_1_3916 P)

omit hL in
theorem ec47247_6126_1_3932 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6126_1_1076 P) ec47247_6126_1_271 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3817 P (ec47247_6126_1_3807 P)

omit hL in
theorem ec47247_6126_1_3933 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_271 (ec47247_6126_1_1076 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec47247_6126_1_1076 P) ec47247_6126_1_271 (ec47247_6126_1_3932 P)

omit hL in
theorem ec47247_6126_1_3944 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_2088 ec47247_6126_1_1139) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3759 P (ec47247_6126_1_3886 P)

omit hL in
theorem ec47247_6126_1_3948 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.mul (Nat.succ (nat_lit 25599)) ec47247_6126_1_2182) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2737 P ec47247_6126_1_2182 Bool.false (nat_lit 25599) (ec47247_6126_1_3944 P)

omit hL in
theorem ec47247_6126_1_3960 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_2002 ec47247_6126_1_2193) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3671 P (ec47247_6126_1_3948 P)

omit hL in
theorem ec47247_6126_1_3961 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) ec47247_6126_1_2432 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_2348 ec47247_6126_1_2432) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2738 P ec47247_6126_1_2348 ec47247_6126_1_2432 Bool.false Bool.false (ec47247_6126_1_3960 P)

omit hL in
theorem ec47247_6126_1_3965 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1097 ec47247_6126_1_1242) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3849 P (ec47247_6126_1_3933 P)

omit hL in
theorem ec47247_6126_1_3966 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.mul (Nat.succ (nat_lit 22399)) ec47247_6126_1_1785) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2737 P ec47247_6126_1_1785 Bool.true (nat_lit 22399) (ec47247_6126_1_3965 P)

end

theorem ec47247_6950_1_29 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

theorem ec47247_6950_1_40 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2.1

theorem ec47247_6950_1_94 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale y (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6950_1_63 P) y) (ec47247_6950_1_63 P) s n d :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec47247_6950_1_63 P)

theorem ec47247_6950_1_290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_6950_1_10 P) ec47247_6950_1_53) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec47247_6950_1_10 P) ec47247_6950_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1

@[reducible] noncomputable def ec47247_6950_1_381 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_372

@[reducible] noncomputable def ec47247_6950_1_387 :
    Nat :=
  ec47247_6950_1_382 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_396 :
    Nat :=
  ec47247_6950_1_381 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_407 :
    Nat :=
  ec47247_6950_1_381 ec47247_6950_1_18

@[reducible] noncomputable def ec47247_6950_1_408 :
    Nat :=
  ec47247_6950_1_382 ec47247_6950_1_18

@[reducible] noncomputable def ec47247_6950_1_421 :
    Nat :=
  ec47247_6950_1_382 ec47247_6950_1_76

@[reducible] noncomputable def ec47247_6950_1_424 :
    Nat :=
  Nat.mul (nat_lit 2) ec47247_6950_1_408

theorem ec47247_6950_1_426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_6950_1_415 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_6950_1_415 P))) (ec47247_6950_1_415 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_6950_1_415 P)

@[reducible] noncomputable def ec47247_6950_1_435 :
    Nat :=
  ec47247_6950_1_381 ec47247_6950_1_76

@[reducible] noncomputable def ec47247_6950_1_450 :
    Nat :=
  ec47247_6950_1_382 ec47247_6950_1_117

@[reducible] noncomputable def ec47247_6950_1_454 :
    Nat :=
  ec47247_6950_1_381 ec47247_6950_1_117

@[reducible] noncomputable def ec47247_6950_1_467 :
    Nat :=
  ec47247_6950_1_381 ec47247_6950_1_171

@[reducible] noncomputable def ec47247_6950_1_475 :
    Nat :=
  Nat.mul (nat_lit 4) ec47247_6950_1_450

@[reducible] noncomputable def ec47247_6950_1_481 :
    Nat :=
  ec47247_6950_1_382 ec47247_6950_1_171

@[reducible] noncomputable def ec47247_6950_1_488 :
    Nat → Nat :=
  Nat.add ec47247_6950_1_467

@[reducible] noncomputable def ec47247_6950_1_499 :
    Nat :=
  ec47247_6950_1_381 ec47247_6950_1_270

@[reducible] noncomputable def ec47247_6950_1_502 :
    Nat :=
  ec47247_6950_1_382 ec47247_6950_1_270

@[reducible] noncomputable def ec47247_6950_1_512 :
    Nat :=
  Nat.mul (nat_lit 5) ec47247_6950_1_499

@[reducible] noncomputable def ec47247_6950_1_515 :
    Nat :=
  ec47247_6950_1_381 ec47247_6950_1_329

@[reducible] noncomputable def ec47247_6950_1_522 :
    Nat :=
  ec47247_6950_1_382 ec47247_6950_1_329

@[reducible] noncomputable def ec47247_6950_1_533 :
    Nat :=
  ec47247_6950_1_381 ec47247_6950_1_358

@[reducible] noncomputable def ec47247_6950_1_534 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6950_1_522

@[reducible] noncomputable def ec47247_6950_1_536 :
    Nat :=
  ec47247_6950_1_382 ec47247_6950_1_358

theorem ec47247_6950_1_546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_6950_1_537 P))) (ec47247_6950_1_537 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_6950_1_537 P)).2

@[reducible] noncomputable def ec47247_6950_1_561 :
    Nat :=
  ec47247_6950_1_17 ec47247_6950_1_534

@[reducible] noncomputable def ec47247_6950_1_589 :
    Nat :=
  Nat.add ec47247_6950_1_407 ec47247_6950_1_387

@[reducible] noncomputable def ec47247_6950_1_602 :
    Nat :=
  Nat.add ec47247_6950_1_396 ec47247_6950_1_421

@[reducible] noncomputable def ec47247_6950_1_611 :
    Nat :=
  ec47247_6950_1_20 ec47247_6950_1_589

@[reducible] noncomputable def ec47247_6950_1_627 :
    Nat :=
  ec47247_6950_1_20 ec47247_6950_1_602

@[reducible] noncomputable def ec47247_6950_1_653 :
    Nat :=
  Nat.add ec47247_6950_1_435 ec47247_6950_1_475

@[reducible] noncomputable def ec47247_6950_1_654 :
    Nat :=
  ec47247_6950_1_488 ec47247_6950_1_424

@[reducible] noncomputable def ec47247_6950_1_667 :
    Nat :=
  ec47247_6950_1_20 ec47247_6950_1_653

@[reducible] noncomputable def ec47247_6950_1_669 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec47247_6950_1_654

@[reducible] noncomputable def ec47247_6950_1_673 :
    Nat :=
  Nat.add ec47247_6950_1_454 ec47247_6950_1_502

theorem ec47247_6950_1_678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6950_1_63 P) ec47247_6950_1_419) (ec47247_6950_1_63 P) Bool.false (nat_lit 1) (nat_lit 5) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_94 P ec47247_6950_1_419 Bool.false (nat_lit 1) (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec47247_6950_1_392 Bool.false (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 5)))

@[reducible] noncomputable def ec47247_6950_1_710 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 39)) ec47247_6950_1_673

@[reducible] noncomputable def ec47247_6950_1_726 :
    Nat :=
  Nat.add ec47247_6950_1_512 ec47247_6950_1_481

@[reducible] noncomputable def ec47247_6950_1_737 :
    Nat :=
  ec47247_6950_1_488 ec47247_6950_1_533

@[reducible] noncomputable def ec47247_6950_1_738 :
    Nat :=
  ec47247_6950_1_9 ec47247_6950_1_726

@[reducible] noncomputable def ec47247_6950_1_748 :
    Nat :=
  ec47247_6950_1_17 ec47247_6950_1_737

@[reducible] noncomputable def ec47247_6950_1_752 :
    Nat :=
  Nat.add ec47247_6950_1_515 ec47247_6950_1_536

@[reducible] noncomputable def ec47247_6950_1_762 :
    Nat :=
  ec47247_6950_1_17 ec47247_6950_1_752

@[reducible] noncomputable def ec47247_6950_1_802 :
    Nat :=
  Nat.add ec47247_6950_1_611 ec47247_6950_1_667

theorem ec47247_6950_1_803 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 4) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec47247_6950_1_544 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec47247_6950_1_63 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec47247_6950_1_544 P) (ec47247_6950_1_63 P) Bool.false (nat_lit 1) (nat_lit 4) (ec47247_6950_1_678 P)

@[reducible] noncomputable def ec47247_6950_1_817 :
    Nat :=
  Nat.add ec47247_6950_1_561 ec47247_6950_1_762

@[reducible] noncomputable def ec47247_6950_1_829 :
    Nat :=
  Nat.add ec47247_6950_1_738 ec47247_6950_1_627

@[reducible] noncomputable def ec47247_6950_1_833 :
    Nat :=
  Nat.add ec47247_6950_1_669 ec47247_6950_1_710

@[reducible] noncomputable def ec47247_6950_1_860 :
    Nat :=
  Nat.add ec47247_6950_1_748 ec47247_6950_1_829

@[reducible] noncomputable def ec47247_6950_1_871 :
    Nat :=
  Nat.add ec47247_6950_1_817 ec47247_6950_1_802

@[reducible] noncomputable def ec47247_6950_1_904 :
    Nat :=
  Nat.add ec47247_6950_1_833 ec47247_6950_1_860

theorem ec47247_6950_1_908 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 496) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 496) ec47247_6950_1_372 (ec47247_6950_1_903 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 496) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 496) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 496) ec47247_6950_1_372 (ec47247_6950_1_903 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_372 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 496) ec47247_6950_1_372 (ec47247_6950_1_903 P)

theorem ec47247_6950_1_909 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 496) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 496) ec47247_6950_1_372 (ec47247_6950_1_903 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 496) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 496) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 496) ec47247_6950_1_372 (ec47247_6950_1_903 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_372 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 496) ec47247_6950_1_372 (ec47247_6950_1_903 P)

theorem ec47247_6950_1_910 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 496) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 496) ec47247_6950_1_372 (ec47247_6950_1_903 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 496) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 496) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 496) ec47247_6950_1_372 (ec47247_6950_1_903 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 496) ec47247_6950_1_372 (ec47247_6950_1_903 P)

theorem ec47247_6950_1_911 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 496) ec47247_6950_1_372 (ec47247_6950_1_903 P) ec47247_6950_1_372 (ec47247_6950_1_903 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 496) ec47247_6950_1_372 (ec47247_6950_1_903 P)

theorem ec47247_6950_1_912 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_907 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_907 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_907 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_6950_1_907 P)

theorem ec47247_6950_1_914 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_907 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_907 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6950_1_907 P)

theorem ec47247_6950_1_915 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_907 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_907 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_907 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6950_1_907 P)

theorem ec47247_6950_1_916 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_907 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_907 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_907 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6950_1_907 P)

theorem ec47247_6950_1_917 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_907 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_907 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6950_1_907 P)

theorem ec47247_6950_1_918 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_907 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_907 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_907 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6950_1_907 P)

theorem ec47247_6950_1_947 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 496) ec47247_6950_1_372 (ec47247_6950_1_903 P) ec47247_6950_1_358 (ec47247_6950_1_899 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_910 P ec47247_6950_1_358 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6950_1_899 P) (ec47247_6950_1_911 P)

theorem ec47247_6950_1_959 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 496) ec47247_6950_1_372 (ec47247_6950_1_903 P) ec47247_6950_1_329 (ec47247_6950_1_878 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_910 P ec47247_6950_1_329 (ec47247_6950_1_404 P) (ec47247_6950_1_878 P) (ec47247_6950_1_947 P)

theorem ec47247_6950_1_962 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 496) ec47247_6950_1_372 (ec47247_6950_1_903 P) ec47247_6950_1_270 (ec47247_6950_1_863 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_910 P ec47247_6950_1_270 (ec47247_6950_1_544 P) (ec47247_6950_1_863 P) (ec47247_6950_1_959 P)

theorem ec47247_6950_1_967 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 496) ec47247_6950_1_372 (ec47247_6950_1_903 P) ec47247_6950_1_171 (ec47247_6950_1_855 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_910 P ec47247_6950_1_171 (ec47247_6950_1_63 P) (ec47247_6950_1_855 P) (ec47247_6950_1_962 P)

theorem ec47247_6950_1_968 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 496) ec47247_6950_1_372 (ec47247_6950_1_903 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6950_1_63 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6950_1_372 ec47247_6950_1_171) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_908 P ec47247_6950_1_171 (ec47247_6950_1_63 P) (ec47247_6950_1_855 P) (ec47247_6950_1_962 P)

theorem ec47247_6950_1_971 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 496) ec47247_6950_1_372 (ec47247_6950_1_903 P) ec47247_6950_1_117 (ec47247_6950_1_836 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_910 P ec47247_6950_1_117 (ec47247_6950_1_560 P) (ec47247_6950_1_836 P) (ec47247_6950_1_967 P)

theorem ec47247_6950_1_974 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 496) ec47247_6950_1_372 (ec47247_6950_1_903 P) ec47247_6950_1_76 (ec47247_6950_1_722 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_910 P ec47247_6950_1_76 (ec47247_6950_1_664 P) (ec47247_6950_1_722 P) (ec47247_6950_1_971 P)

theorem ec47247_6950_1_976 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 496) ec47247_6950_1_372 (ec47247_6950_1_903 P) ec47247_6950_1_18 (ec47247_6950_1_505 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_910 P ec47247_6950_1_18 (ec47247_6950_1_432 P) (ec47247_6950_1_505 P) (ec47247_6950_1_974 P)

theorem ec47247_6950_1_1007 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_907 P) (Nat.add ec47247_6950_1_669 ec47247_6950_1_710) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_915 P ec47247_6950_1_669 ec47247_6950_1_710 Bool.false Bool.false (ec47247_6950_1_917 P ec47247_6950_1_654 Bool.false (nat_lit 4) (ec47247_6950_1_916 P (ec47247_6950_1_63 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec47247_6950_1_432 P)) ec47247_6950_1_467 ec47247_6950_1_424 (ec47247_6950_1_968 P) (ec47247_6950_1_914 P (ec47247_6950_1_432 P) ec47247_6950_1_408 (nat_lit 2) (ec47247_6950_1_909 P ec47247_6950_1_18 (ec47247_6950_1_432 P) (ec47247_6950_1_505 P) (ec47247_6950_1_974 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec47247_6950_1_432 P) (ec47247_6950_1_63 P) Bool.false (nat_lit 1) (nat_lit 1) (ec47247_6950_1_94 P ec47247_6950_1_234 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec47247_6950_1_153 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))))) (ec47247_6950_1_917 P ec47247_6950_1_673 Bool.false (nat_lit 39) (ec47247_6950_1_912 P (ec47247_6950_1_560 P) (ec47247_6950_1_544 P) ec47247_6950_1_454 ec47247_6950_1_502 (ec47247_6950_1_908 P ec47247_6950_1_117 (ec47247_6950_1_560 P) (ec47247_6950_1_836 P) (ec47247_6950_1_967 P)) (ec47247_6950_1_909 P ec47247_6950_1_270 (ec47247_6950_1_544 P) (ec47247_6950_1_863 P) (ec47247_6950_1_959 P)) (ec47247_6950_1_546 P)))

theorem ec47247_6950_1_1010 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_907 P) ec47247_6950_1_860 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_907 P) (Nat.add ec47247_6950_1_833 ec47247_6950_1_860) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_915 P ec47247_6950_1_833 ec47247_6950_1_860 Bool.false Bool.true (ec47247_6950_1_1007 P)

theorem ec47247_6950_1_1013 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_907 P) (Nat.add ec47247_6950_1_611 ec47247_6950_1_667) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_915 P ec47247_6950_1_611 ec47247_6950_1_667 Bool.false Bool.false (ec47247_6950_1_917 P ec47247_6950_1_589 Bool.false (nat_lit 9) (ec47247_6950_1_916 P (ec47247_6950_1_432 P) (ec47247_6950_1_453 P) ec47247_6950_1_407 ec47247_6950_1_387 (ec47247_6950_1_908 P ec47247_6950_1_18 (ec47247_6950_1_432 P) (ec47247_6950_1_505 P) (ec47247_6950_1_974 P)) (ec47247_6950_1_909 P (nat_lit 1) (ec47247_6950_1_453 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 496)) (ec47247_6950_1_976 P)) (ec47247_6950_1_426 P).2)) (ec47247_6950_1_917 P ec47247_6950_1_653 Bool.false (nat_lit 9) (ec47247_6950_1_912 P (ec47247_6950_1_664 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_6950_1_560 P)) ec47247_6950_1_435 ec47247_6950_1_475 (ec47247_6950_1_908 P ec47247_6950_1_76 (ec47247_6950_1_664 P) (ec47247_6950_1_722 P) (ec47247_6950_1_971 P)) (ec47247_6950_1_914 P (ec47247_6950_1_560 P) ec47247_6950_1_450 (nat_lit 4) (ec47247_6950_1_909 P ec47247_6950_1_117 (ec47247_6950_1_560 P) (ec47247_6950_1_836 P) (ec47247_6950_1_967 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec47247_6950_1_541 P) ec47247_6950_1_70 (@Eq.refl.{1} Bool Bool.true)).2.2.1))

theorem ec47247_6950_1_1029 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_907 P) (Nat.add ec47247_6950_1_817 ec47247_6950_1_802) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_915 P ec47247_6950_1_817 ec47247_6950_1_802 Bool.false Bool.false (ec47247_6950_1_915 P ec47247_6950_1_561 ec47247_6950_1_762 Bool.false Bool.false (ec47247_6950_1_917 P ec47247_6950_1_534 Bool.false (nat_lit 2) (ec47247_6950_1_918 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6950_1_404 P) (nat_lit 0) ec47247_6950_1_522 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6950_1_907 P)) (ec47247_6950_1_909 P ec47247_6950_1_329 (ec47247_6950_1_404 P) (ec47247_6950_1_878 P) (ec47247_6950_1_947 P)) (ec47247_6950_1_290 P))) (ec47247_6950_1_917 P ec47247_6950_1_752 Bool.false (nat_lit 2) (ec47247_6950_1_918 P (ec47247_6950_1_404 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6950_1_515 ec47247_6950_1_536 (ec47247_6950_1_908 P ec47247_6950_1_329 (ec47247_6950_1_404 P) (ec47247_6950_1_878 P) (ec47247_6950_1_947 P)) (ec47247_6950_1_909 P ec47247_6950_1_358 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6950_1_899 P) (ec47247_6950_1_911 P)) (ec47247_6950_1_40 P)))) (ec47247_6950_1_1013 P)

theorem ec47247_6950_1_1032 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_907 P) ec47247_6950_1_904 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_907 P) (Nat.add ec47247_6950_1_871 ec47247_6950_1_904) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_915 P ec47247_6950_1_871 ec47247_6950_1_904 Bool.false Bool.true (ec47247_6950_1_1029 P)

theorem ec47247_6950_1_1070 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (ec47247_6950_1_22 (ec47247_6950_1_656 P) (ec47247_6950_1_420 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (ec47247_6950_1_22 (ec47247_6950_1_656 P) (ec47247_6950_1_420 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 496) ec47247_6950_1_372 (ec47247_6950_1_903 P) (Nat.add ec47247_6950_1_871 ec47247_6950_1_904) (ec47247_6950_1_1032 P (ec47247_6950_1_1010 P (ec47247_6950_1_915 P ec47247_6950_1_748 ec47247_6950_1_829 Bool.false Bool.true (ec47247_6950_1_917 P ec47247_6950_1_737 Bool.false (nat_lit 2) (ec47247_6950_1_912 P (ec47247_6950_1_63 P) (ec47247_6950_1_6 P) ec47247_6950_1_467 ec47247_6950_1_533 (ec47247_6950_1_968 P) (ec47247_6950_1_908 P ec47247_6950_1_358 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6950_1_899 P) (ec47247_6950_1_911 P)) (ec47247_6950_1_29 P))) (ec47247_6950_1_915 P ec47247_6950_1_738 ec47247_6950_1_627 Bool.false Bool.true (ec47247_6950_1_917 P ec47247_6950_1_726 Bool.false (nat_lit 7) (ec47247_6950_1_912 P (ec47247_6950_1_557 P) (ec47247_6950_1_63 P) ec47247_6950_1_512 ec47247_6950_1_481 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6950_1_907 P) (ec47247_6950_1_544 P) ec47247_6950_1_499 (nat_lit 5) (ec47247_6950_1_908 P ec47247_6950_1_270 (ec47247_6950_1_544 P) (ec47247_6950_1_863 P) (ec47247_6950_1_959 P))) (ec47247_6950_1_909 P ec47247_6950_1_171 (ec47247_6950_1_63 P) (ec47247_6950_1_855 P) (ec47247_6950_1_962 P)) (ec47247_6950_1_803 P))) (ec47247_6950_1_917 P ec47247_6950_1_602 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6950_1_907 P) (ec47247_6950_1_453 P) (ec47247_6950_1_664 P) ec47247_6950_1_396 ec47247_6950_1_421 (ec47247_6950_1_908 P (nat_lit 1) (ec47247_6950_1_453 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 496)) (ec47247_6950_1_976 P)) (ec47247_6950_1_909 P ec47247_6950_1_76 (ec47247_6950_1_664 P) (ec47247_6950_1_722 P) (ec47247_6950_1_971 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec47247_6950_1_420 P) (ec47247_6950_1_656 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec47247_6950_1_656 P) (ec47247_6950_1_420 P) h) (ec47247_6950_1_426 P).1))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec47247_6950_1_1071 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), ec47247_6950_1_22 (ec47247_6950_1_656 P) (ec47247_6950_1_420 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Classical.byContradiction (ec47247_6950_1_22 (ec47247_6950_1_656 P) (ec47247_6950_1_420 P)) (ec47247_6950_1_1070 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_NetworkExistence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of simultaneous transports at the simulation primes

Ordinary box expansion gives a common transport from the initial box
to an intermediate box. From there, expand to the scale of the padding
list, realize the central translation, and return along the translated
expansion. At each helper the second transport agrees with the target
modulo a prime power. Both transports use integer matrices.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real Filter

attribute [local instance] s_ne_zero

/-! ## Three scales besides those internal to `CentralTransport` -/

variable (P : ProbeParameters)

variable {P}

/-! ## Assembling on common lists -/

/-! ## Invoking the construction at sufficiently large q -/

@[reducible] noncomputable def ec53021_7088_1_4 :
    {n : Nat} → Mul.{0} (@OAI.LinearAlgebra.Unitriangular.{0} n Int Int.instCommRing) :=
  @OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


