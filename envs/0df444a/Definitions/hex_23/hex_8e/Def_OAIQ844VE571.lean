-- Prove2me | Definitions.hex_23.hex_8e.Def_OAIQ844VE571
-- name    : OAIQ844VE571
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T07:38:37.871589+00:00
-- url     : https://prove2.me/theorems/238e7e59-cc09-5c9b-be4f-f6859add5fde
-- title:
--   Definitions bundle OAIQ844VE571 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 675 declarations of OpenAI's Lean: 262 definitions and 413 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_812`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1001`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1002`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1005`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1013`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1021`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1023`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1025`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1028`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1030`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1032`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1046`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1047`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1052`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1058`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1059`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1060`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1061`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1066`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1068`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1071`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1072`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1074`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1075`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1077`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1079`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1142`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1143` and 222 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CongruenceCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruenceCorrection.lean), [`EffectiveVojta_Obstruction_TransportSchedule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportSchedule.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE563`, `OAIQ844VE564` and `OAIQ844VE565` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE577` and `OAIQ844VE578`.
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
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
@[reducible] noncomputable def ec47247_6126_1_818 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_788

omit hL in
@[reducible] noncomputable def ec47247_6126_1_852 :
    Nat :=
  ec47247_6126_1_818 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_855 :
    Nat :=
  Nat.add ec47247_6126_1_487 ec47247_6126_1_550

omit hL in
@[reducible] noncomputable def ec47247_6126_1_884 :
    Nat :=
  ec47247_6126_1_818 ec47247_6126_1_46

omit hL in
@[reducible] noncomputable def ec47247_6126_1_895 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_862

omit hL in
@[reducible] noncomputable def ec47247_6126_1_896 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_862

omit hL in
@[reducible] noncomputable def ec47247_6126_1_901 :
    Nat :=
  ec47247_6126_1_818 ec47247_6126_1_106

omit hL in
@[reducible] noncomputable def ec47247_6126_1_920 :
    Nat :=
  ec47247_6126_1_896 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_925 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_884

omit hL in
@[reducible] noncomputable def ec47247_6126_1_932 :
    Nat :=
  ec47247_6126_1_895 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_937 :
    Nat :=
  Nat.mul (nat_lit 70) ec47247_6126_1_884

omit hL in
@[reducible] noncomputable def ec47247_6126_1_944 :
    Nat :=
  ec47247_6126_1_895 ec47247_6126_1_87

omit hL in
@[reducible] noncomputable def ec47247_6126_1_945 :
    Nat :=
  ec47247_6126_1_896 ec47247_6126_1_87

omit hL in
@[reducible] noncomputable def ec47247_6126_1_951 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec47247_6126_1_932

omit hL in
@[reducible] noncomputable def ec47247_6126_1_952 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_932

omit hL in
@[reducible] noncomputable def ec47247_6126_1_960 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec47247_6126_1_920

omit hL in
@[reducible] noncomputable def ec47247_6126_1_972 :
    Nat :=
  ec47247_6126_1_818 ec47247_6126_1_199

omit hL in
@[reducible] noncomputable def ec47247_6126_1_978 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 18446744073709551615929)) ec47247_6126_1_925

omit hL in
@[reducible] noncomputable def ec47247_6126_1_984 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_962

omit hL in
@[reducible] noncomputable def ec47247_6126_1_988 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_955

omit hL in
@[reducible] noncomputable def ec47247_6126_1_991 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_955

omit hL in
@[reducible] noncomputable def ec47247_6126_1_992 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_962

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1001 :
    Nat :=
  ec47247_6126_1_818 ec47247_6126_1_325

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1002 :
    Nat :=
  Nat.mul (nat_lit 2) ec47247_6126_1_972

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1005 :
    Nat :=
  ec47247_6126_1_984 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1013 :
    Nat :=
  ec47247_6126_1_895 ec47247_6126_1_124

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1021 :
    Nat :=
  Nat.mul (nat_lit 65536) ec47247_6126_1_945

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1023 :
    Nat :=
  ec47247_6126_1_988 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1025 :
    Nat :=
  ec47247_6126_1_992 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1028 :
    Nat :=
  ec47247_6126_1_896 ec47247_6126_1_124

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1030 :
    Nat :=
  ec47247_6126_1_991 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1032 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 23259732769385465321344729087)) ec47247_6126_1_952

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1046 :
    Nat :=
  ec47247_6126_1_818 ec47247_6126_1_488

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1047 :
    Nat :=
  ec47247_6126_1_896 ec47247_6126_1_213

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1052 :
    Nat :=
  ec47247_6126_1_988 ec47247_6126_1_35

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1058 :
    Nat :=
  ec47247_6126_1_895 ec47247_6126_1_213

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1059 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec47247_6126_1_1005

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1060 :
    Nat :=
  ec47247_6126_1_991 ec47247_6126_1_35

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1061 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec47247_6126_1_1025

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1066 :
    Nat :=
  Nat.add ec47247_6126_1_855 ec47247_6126_1_331

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1068 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_1025

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1071 :
    Nat :=
  ec47247_6126_1_984 ec47247_6126_1_51

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1072 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec47247_6126_1_1030

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1074 :
    Nat :=
  ec47247_6126_1_992 ec47247_6126_1_51

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1075 :
    Nat :=
  Nat.mul (nat_lit 70) ec47247_6126_1_1025

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1077 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_1023

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1079 :
    Nat :=
  Nat.mul (nat_lit 70) ec47247_6126_1_1023

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1107 :
    Nat :=
  ec47247_6126_1_992 ec47247_6126_1_147

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1108 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_6126_1_1071

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1118 :
    Nat :=
  ec47247_6126_1_991 ec47247_6126_1_148

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1119 :
    Nat :=
  Nat.mul (nat_lit 2) ec47247_6126_1_1074

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1122 :
    Nat :=
  ec47247_6126_1_896 ec47247_6126_1_384

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1123 :
    Nat :=
  ec47247_6126_1_818 ec47247_6126_1_585

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1124 :
    Nat :=
  ec47247_6126_1_895 ec47247_6126_1_384

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1125 :
    Nat :=
  ec47247_6126_1_984 ec47247_6126_1_147

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1127 :
    Nat :=
  Nat.mul (nat_lit 1) ec47247_6126_1_1074

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1130 :
    Nat :=
  ec47247_6126_1_988 ec47247_6126_1_148

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1132 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 11068046444225730969529)) ec47247_6126_1_1077

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1134 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3496213470307060829176509104127)) ec47247_6126_1_1068

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1142 :
    Nat :=
  ec47247_6126_1_895 ec47247_6126_1_438

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1143 :
    Nat :=
  ec47247_6126_1_991 ec47247_6126_1_214

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1144 :
    Nat :=
  ec47247_6126_1_896 ec47247_6126_1_438

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1153 :
    Nat :=
  ec47247_6126_1_818 ec47247_6126_1_631

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1155 :
    Nat :=
  ec47247_6126_1_984 ec47247_6126_1_246

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1159 :
    Nat :=
  ec47247_6126_1_992 ec47247_6126_1_246

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1160 :
    Nat :=
  ec47247_6126_1_988 ec47247_6126_1_214

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1185 :
    Nat :=
  Nat.mul (nat_lit 2) ec47247_6126_1_1160

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1189 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_6126_1_1143

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1194 :
    Nat :=
  ec47247_6126_1_895 ec47247_6126_1_546

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1199 :
    Nat :=
  ec47247_6126_1_992 ec47247_6126_1_323

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1201 :
    Nat :=
  ec47247_6126_1_984 ec47247_6126_1_323

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1202 :
    Nat :=
  ec47247_6126_1_896 ec47247_6126_1_546

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1206 :
    Nat :=
  Nat.mul (nat_lit 380) ec47247_6126_1_1142

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1207 :
    Nat :=
  Nat.mul (nat_lit 10000) ec47247_6126_1_1144

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1209 :
    Nat :=
  Nat.mul (nat_lit 10000) ec47247_6126_1_1155

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1211 :
    Nat :=
  ec47247_6126_1_991 ec47247_6126_1_391

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1212 :
    Nat :=
  Nat.mul (nat_lit 360) ec47247_6126_1_1159

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1220 :
    Nat :=
  ec47247_6126_1_988 ec47247_6126_1_391

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1225 :
    Nat :=
  ec47247_6126_1_818 ec47247_6126_1_673

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1232 :
    Nat :=
  ec47247_6126_1_818 ec47247_6126_1_714

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1243 :
    Nat :=
  ec47247_6126_1_896 ec47247_6126_1_643

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1251 :
    Nat :=
  ec47247_6126_1_895 ec47247_6126_1_643

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1258 :
    Nat :=
  ec47247_6126_1_992 ec47247_6126_1_490

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1261 :
    Nat :=
  ec47247_6126_1_988 ec47247_6126_1_409

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1262 :
    Nat :=
  ec47247_6126_1_991 ec47247_6126_1_409

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1284 :
    Nat :=
  ec47247_6126_1_818 ec47247_6126_1_740

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1294 :
    Nat :=
  ec47247_6126_1_896 ec47247_6126_1_683

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1297 :
    Nat :=
  ec47247_6126_1_991 ec47247_6126_1_565

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1307 :
    Nat :=
  ec47247_6126_1_984 ec47247_6126_1_534

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1309 :
    Nat :=
  ec47247_6126_1_988 ec47247_6126_1_565

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1317 :
    Nat :=
  ec47247_6126_1_992 ec47247_6126_1_534

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1318 :
    Nat :=
  ec47247_6126_1_895 ec47247_6126_1_683

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1320 :
    Nat :=
  Nat.mul (nat_lit 360) ec47247_6126_1_1232

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1325 :
    Nat :=
  ec47247_6126_1_984 ec47247_6126_1_638

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1329 :
    Nat :=
  ec47247_6126_1_988 ec47247_6126_1_632

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1332 :
    Nat :=
  ec47247_6126_1_991 ec47247_6126_1_632

omit hL in
theorem ec47247_6126_1_1335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec47247_6126_1_155 P) (ec47247_6126_1_1197 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_155 P) (ec47247_6126_1_1197 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_190 P (ec47247_6126_1_1197 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1336 :
    Nat :=
  Nat.mul (nat_lit 65536) ec47247_6126_1_1307

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1339 :
    Nat :=
  ec47247_6126_1_992 ec47247_6126_1_638

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1344 :
    Nat :=
  ec47247_6126_1_896 ec47247_6126_1_723

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1345 :
    Nat :=
  ec47247_6126_1_895 ec47247_6126_1_723

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1365 :
    Nat :=
  Nat.mul (nat_lit 360) ec47247_6126_1_1329

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1372 :
    Nat :=
  Nat.mul (nat_lit 300) ec47247_6126_1_1325

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1374 :
    Nat :=
  ec47247_6126_1_991 ec47247_6126_1_671

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1377 :
    Nat :=
  Nat.mul (nat_lit 380) ec47247_6126_1_1332

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1378 :
    Nat :=
  ec47247_6126_1_988 ec47247_6126_1_671

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1384 :
    Nat :=
  ec47247_6126_1_992 ec47247_6126_1_651

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1388 :
    Nat :=
  ec47247_6126_1_895 ec47247_6126_1_749

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1392 :
    Nat :=
  ec47247_6126_1_984 ec47247_6126_1_651

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1395 :
    Nat :=
  ec47247_6126_1_896 ec47247_6126_1_749

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1400 :
    Nat :=
  ec47247_6126_1_988 ec47247_6126_1_722

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1405 :
    Nat :=
  ec47247_6126_1_984 ec47247_6126_1_708

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1407 :
    Nat :=
  ec47247_6126_1_991 ec47247_6126_1_722

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1408 :
    Nat :=
  ec47247_6126_1_896 ec47247_6126_1_807

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1411 :
    Nat :=
  ec47247_6126_1_895 ec47247_6126_1_807

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1415 :
    Nat :=
  ec47247_6126_1_992 ec47247_6126_1_708

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1418 :
    Nat :=
  ec47247_6126_1_647 ec47247_6126_1_1066

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1433 :
    Nat :=
  ec47247_6126_1_895 ec47247_6126_1_854

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1434 :
    Nat :=
  ec47247_6126_1_992 ec47247_6126_1_759

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1436 :
    Nat :=
  ec47247_6126_1_896 ec47247_6126_1_854

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1440 :
    Nat :=
  ec47247_6126_1_988 ec47247_6126_1_760

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1443 :
    Nat :=
  ec47247_6126_1_984 ec47247_6126_1_759

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1472 :
    Nat :=
  ec47247_6126_1_992 ec47247_6126_1_794

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1474 :
    Nat :=
  ec47247_6126_1_988 ec47247_6126_1_793

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1483 :
    Nat :=
  ec47247_6126_1_991 ec47247_6126_1_793

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1485 :
    Nat :=
  Nat.mul (nat_lit 4) ec47247_6126_1_1436

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1486 :
    Nat :=
  ec47247_6126_1_984 ec47247_6126_1_794

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1522 :
    Nat :=
  ec47247_6126_1_984 ec47247_6126_1_836

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1530 :
    Nat :=
  ec47247_6126_1_991 ec47247_6126_1_833

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1535 :
    Nat :=
  ec47247_6126_1_988 ec47247_6126_1_833

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1545 :
    Nat :=
  ec47247_6126_1_992 ec47247_6126_1_836

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1576 :
    Nat :=
  ec47247_6126_1_991 ec47247_6126_1_883

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1579 :
    Nat :=
  ec47247_6126_1_992 ec47247_6126_1_885

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1586 :
    Nat :=
  ec47247_6126_1_984 ec47247_6126_1_885

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1598 :
    Nat :=
  ec47247_6126_1_988 ec47247_6126_1_883

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1605 :
    Nat :=
  ec47247_6126_1_984 ec47247_6126_1_931

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1609 :
    Nat :=
  ec47247_6126_1_988 ec47247_6126_1_936

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1615 :
    Nat :=
  ec47247_6126_1_991 ec47247_6126_1_936

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1616 :
    Nat :=
  ec47247_6126_1_992 ec47247_6126_1_931

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1691 :
    Nat :=
  Nat.add ec47247_6126_1_1047 ec47247_6126_1_1013

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1699 :
    Nat :=
  Nat.add ec47247_6126_1_960 ec47247_6126_1_1124

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1708 :
    Nat :=
  Nat.add ec47247_6126_1_901 ec47247_6126_1_1225

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1712 :
    Nat :=
  ec47247_6126_1_33 ec47247_6126_1_1691

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1713 :
    Nat :=
  ec47247_6126_1_38 ec47247_6126_1_1699

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1719 :
    Nat :=
  Nat.add ec47247_6126_1_1107 ec47247_6126_1_1061

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1723 :
    Nat :=
  Nat.add ec47247_6126_1_1108 ec47247_6126_1_1075

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1725 :
    Nat :=
  Nat.add ec47247_6126_1_1059 ec47247_6126_1_1107

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1747 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 189530111998)) ec47247_6126_1_1725

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1751 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 589823)) ec47247_6126_1_1723

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1752 :
    Nat :=
  Nat.add ec47247_6126_1_1220 ec47247_6126_1_1052

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1753 :
    Nat :=
  Nat.add ec47247_6126_1_1125 ec47247_6126_1_1159

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1755 :
    Nat :=
  Nat.add ec47247_6126_1_1122 ec47247_6126_1_1142

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1760 :
    Nat :=
  Nat.add ec47247_6126_1_1206 ec47247_6126_1_1058

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1761 :
    Nat :=
  Nat.add ec47247_6126_1_1189 ec47247_6126_1_1079

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1777 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 189530111999)) ec47247_6126_1_1753

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1778 :
    Nat :=
  ec47247_6126_1_38 ec47247_6126_1_1755

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1780 :
    Nat :=
  ec47247_6126_1_33 ec47247_6126_1_1760

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1784 :
    Nat :=
  Nat.add ec47247_6126_1_1072 ec47247_6126_1_1309

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1790 :
    Nat :=
  Nat.add ec47247_6126_1_1258 ec47247_6126_1_1127

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1792 :
    Nat :=
  Nat.add ec47247_6126_1_1118 ec47247_6126_1_1261

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1797 :
    Nat :=
  Nat.add ec47247_6126_1_1028 ec47247_6126_1_1395

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1806 :
    Nat :=
  ec47247_6126_1_68 ec47247_6126_1_1792

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1809 :
    Nat :=
  ec47247_6126_1_82 ec47247_6126_1_1784

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1815 :
    Nat :=
  Nat.add ec47247_6126_1_1202 ec47247_6126_1_1251

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1816 :
    Nat :=
  Nat.add ec47247_6126_1_1433 ec47247_6126_1_951

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1829 :
    Nat :=
  Nat.add ec47247_6126_1_1207 ec47247_6126_1_1345

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1848 :
    Nat :=
  Nat.add ec47247_6126_1_1378 ec47247_6126_1_1185

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1854 :
    Nat :=
  Nat.add ec47247_6126_1_1320 ec47247_6126_1_1284

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1865 :
    Nat :=
  ec47247_6126_1_33 ec47247_6126_1_1829

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1870 :
    Nat :=
  Nat.add ec47247_6126_1_1344 ec47247_6126_1_1318

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1871 :
    Nat :=
  Nat.add ec47247_6126_1_1211 ec47247_6126_1_1400

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1872 :
    Nat :=
  Nat.add ec47247_6126_1_1262 ec47247_6126_1_1377

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1873 :
    Nat :=
  Nat.add ec47247_6126_1_1297 ec47247_6126_1_1329

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1874 :
    Nat :=
  Nat.add ec47247_6126_1_1209 ec47247_6126_1_1415

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1879 :
    Nat :=
  ec47247_6126_1_68 ec47247_6126_1_1854

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1886 :
    Nat :=
  Nat.add ec47247_6126_1_1443 ec47247_6126_1_1199

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1887 :
    Nat :=
  Nat.add ec47247_6126_1_1372 ec47247_6126_1_1317

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1895 :
    Nat :=
  Nat.add ec47247_6126_1_1294 ec47247_6126_1_1388

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1896 :
    Nat :=
  ec47247_6126_1_82 ec47247_6126_1_1873

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1897 :
    Nat :=
  ec47247_6126_1_70 ec47247_6126_1_1874

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1898 :
    Nat :=
  ec47247_6126_1_68 ec47247_6126_1_1872

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1899 :
    Nat :=
  ec47247_6126_1_33 ec47247_6126_1_1870

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1900 :
    Nat :=
  ec47247_6126_1_68 ec47247_6126_1_1871

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1903 :
    Nat :=
  Nat.add ec47247_6126_1_1485 ec47247_6126_1_1194

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1904 :
    Nat :=
  Nat.add ec47247_6126_1_1130 ec47247_6126_1_1598

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1912 :
    Nat :=
  ec47247_6126_1_70 ec47247_6126_1_1886

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1913 :
    Nat :=
  ec47247_6126_1_33 ec47247_6126_1_1895

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1915 :
    Nat :=
  ec47247_6126_1_63 ec47247_6126_1_1887

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1932 :
    Nat :=
  Nat.add ec47247_6126_1_1405 ec47247_6126_1_1384

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1940 :
    Nat :=
  Nat.add ec47247_6126_1_1212 ec47247_6126_1_1616

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1955 :
    Nat :=
  ec47247_6126_1_70 ec47247_6126_1_1932

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1956 :
    Nat :=
  Nat.add ec47247_6126_1_1411 ec47247_6126_1_1433

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1958 :
    Nat :=
  Nat.add ec47247_6126_1_1407 ec47247_6126_1_1440

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1963 :
    Nat :=
  ec47247_6126_1_70 ec47247_6126_1_1940

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1968 :
    Nat :=
  Nat.add ec47247_6126_1_1392 ec47247_6126_1_1545

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1969 :
    Nat :=
  Nat.add ec47247_6126_1_1586 ec47247_6126_1_1339

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1976 :
    Nat :=
  ec47247_6126_1_68 ec47247_6126_1_1958

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1993 :
    Nat :=
  ec47247_6126_1_70 ec47247_6126_1_1968

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1995 :
    Nat :=
  ec47247_6126_1_70 ec47247_6126_1_1969

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1996 :
    Nat :=
  Nat.add ec47247_6126_1_1365 ec47247_6126_1_1609

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2006 :
    Nat :=
  Nat.add ec47247_6126_1_1486 ec47247_6126_1_1522

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2009 :
    Nat :=
  ec47247_6126_1_68 ec47247_6126_1_1996

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2015 :
    Nat :=
  Nat.add ec47247_6126_1_1797 ec47247_6126_1_944

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2020 :
    Nat :=
  Nat.add ec47247_6126_1_1530 ec47247_6126_1_1576

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2022 :
    Nat :=
  Nat.add ec47247_6126_1_1605 ec47247_6126_1_1472

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2028 :
    Nat :=
  ec47247_6126_1_33 ec47247_6126_1_2015

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2035 :
    Nat :=
  Nat.add ec47247_6126_1_1021 ec47247_6126_1_1816

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2036 :
    Nat :=
  Nat.add ec47247_6126_1_1615 ec47247_6126_1_1535

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2041 :
    Nat :=
  ec47247_6126_1_70 ec47247_6126_1_2022

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2045 :
    Nat :=
  Nat.add ec47247_6126_1_1336 ec47247_6126_1_1719

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2052 :
    Nat :=
  ec47247_6126_1_68 ec47247_6126_1_2036

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2054 :
    Nat :=
  ec47247_6126_1_74 ec47247_6126_1_2035

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2059 :
    Nat :=
  Nat.add ec47247_6126_1_1201 ec47247_6126_1_1790

omit hL in
theorem ec47247_6126_1_2062 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2017 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2017 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_236 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_294 (ec47247_6126_1_2017 P)

omit hL in
theorem ec47247_6126_1_2066 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2017 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2017 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_236 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_352 (ec47247_6126_1_2017 P)

omit hL in
theorem ec47247_6126_1_2067 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2017 P) ec47247_6126_1_236 (ec47247_6126_1_2017 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_355 (ec47247_6126_1_2017 P)

omit hL in
theorem ec47247_6126_1_2068 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2017 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2017 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_373 (ec47247_6126_1_2017 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2077 :
    Nat :=
  ec47247_6126_1_70 ec47247_6126_1_2059

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2081 :
    Nat :=
  Nat.add ec47247_6126_1_1374 ec47247_6126_1_1752

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2098 :
    Nat :=
  ec47247_6126_1_68 ec47247_6126_1_2081

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2104 :
    Nat :=
  Nat.add ec47247_6126_1_1060 ec47247_6126_1_1904

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2114 :
    Nat :=
  ec47247_6126_1_68 ec47247_6126_1_2104

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2139 :
    Nat :=
  Nat.add ec47247_6126_1_1483 ec47247_6126_1_1848

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2144 :
    Nat :=
  Nat.add ec47247_6126_1_1243 ec47247_6126_1_1956

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2148 :
    Nat :=
  ec47247_6126_1_68 ec47247_6126_1_2139

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2154 :
    Nat :=
  ec47247_6126_1_74 ec47247_6126_1_2144

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2162 :
    Nat :=
  Nat.add ec47247_6126_1_1751 ec47247_6126_1_1777

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2172 :
    Nat :=
  Nat.add ec47247_6126_1_1778 ec47247_6126_1_1815

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2176 :
    Nat :=
  Nat.add ec47247_6126_1_2006 ec47247_6126_1_1434

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2187 :
    Nat :=
  Nat.add ec47247_6126_1_1713 ec47247_6126_1_1903

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2189 :
    Nat :=
  ec47247_6126_1_70 ec47247_6126_1_2176

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2196 :
    Nat :=
  Nat.add ec47247_6126_1_2020 ec47247_6126_1_1474

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2198 :
    Nat :=
  Nat.add ec47247_6126_1_1761 ec47247_6126_1_1896

omit hL in
theorem ec47247_6126_1_2200 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2173 P) ec47247_6126_1_236 (ec47247_6126_1_2173 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_355 (ec47247_6126_1_2173 P)

omit hL in
theorem ec47247_6126_1_2201 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2173 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2173 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_236 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_352 (ec47247_6126_1_2173 P)

omit hL in
theorem ec47247_6126_1_2203 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2173 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2173 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_373 (ec47247_6126_1_2173 P)

omit hL in
theorem ec47247_6126_1_2204 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2173 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2173 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_236 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_294 (ec47247_6126_1_2173 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2206 :
    Nat :=
  ec47247_6126_1_68 ec47247_6126_1_2196

omit hL in
theorem ec47247_6126_1_2209 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_987 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_987 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6126_1_1082 P).2.2.2.2.2.2.2.2.2.2.1 (ec47247_6126_1_2108 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2219 :
    Nat :=
  Nat.add ec47247_6126_1_1780 ec47247_6126_1_1913

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2220 :
    Nat :=
  Nat.add ec47247_6126_1_1809 ec47247_6126_1_1900

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2249 :
    Nat :=
  Nat.add ec47247_6126_1_1134 ec47247_6126_1_2162

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2253 :
    Nat :=
  Nat.add ec47247_6126_1_2009 ec47247_6126_1_1806

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2255 :
    Nat :=
  Nat.add ec47247_6126_1_1032 ec47247_6126_1_2172

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2257 :
    Nat :=
  Nat.add ec47247_6126_1_1747 ec47247_6126_1_2077

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2258 :
    Nat :=
  Nat.add ec47247_6126_1_1915 ec47247_6126_1_1955

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2272 :
    Nat :=
  Nat.add ec47247_6126_1_1132 ec47247_6126_1_2198

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2282 :
    Nat :=
  Nat.add ec47247_6126_1_1897 ec47247_6126_1_2041

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2283 :
    Nat :=
  Nat.add ec47247_6126_1_1963 ec47247_6126_1_1993

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2302 :
    Nat :=
  Nat.add ec47247_6126_1_1976 ec47247_6126_1_2052

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2304 :
    Nat :=
  Nat.add ec47247_6126_1_2045 ec47247_6126_1_1995

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2313 :
    Nat :=
  Nat.add ec47247_6126_1_2028 ec47247_6126_1_2054

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2317 :
    Nat :=
  Nat.add ec47247_6126_1_2154 ec47247_6126_1_1865

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2326 :
    Nat :=
  Nat.add ec47247_6126_1_1712 ec47247_6126_1_2219

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2338 :
    Nat :=
  Nat.add ec47247_6126_1_1912 ec47247_6126_1_2189

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2343 :
    Nat :=
  Nat.add ec47247_6126_1_2098 ec47247_6126_1_2148

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2390 :
    Nat :=
  Nat.add ec47247_6126_1_2206 ec47247_6126_1_2114

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2431 :
    Nat :=
  Nat.add ec47247_6126_1_1899 ec47247_6126_1_2317

omit hL in
theorem ec47247_6126_1_2439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2017 P) ec47247_6126_1_140 (ec47247_6126_1_1686 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2068 P ec47247_6126_1_140 (ec47247_6126_1_1197 P) (ec47247_6126_1_1686 P) (ec47247_6126_1_2067 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2459 :
    Nat :=
  Nat.add ec47247_6126_1_1898 ec47247_6126_1_2390

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2461 :
    Nat :=
  Nat.add ec47247_6126_1_2313 ec47247_6126_1_2187

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2467 :
    Nat :=
  Nat.add ec47247_6126_1_2258 ec47247_6126_1_2282

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2470 :
    Nat :=
  Nat.add ec47247_6126_1_2302 ec47247_6126_1_2253

omit hL in
theorem ec47247_6126_1_2474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206545800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206545800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206545800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P)

omit hL in
theorem ec47247_6126_1_2475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206545800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206545800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206545800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_788 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P)

omit hL in
theorem ec47247_6126_1_2476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P) ec47247_6126_1_788 (ec47247_6126_1_2464 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P)

omit hL in
theorem ec47247_6126_1_2477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206545800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206545800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206545800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_788 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P)

omit hL in
theorem ec47247_6126_1_2479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2478 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2478 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_2478 P)

omit hL in
theorem ec47247_6126_1_2480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_2478 P)

omit hL in
theorem ec47247_6126_1_2481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_2478 P)

omit hL in
theorem ec47247_6126_1_2482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2478 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2478 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_2478 P)

omit hL in
theorem ec47247_6126_1_2483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2478 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2478 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6126_1_2478 P)

omit hL in
theorem ec47247_6126_1_2484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2478 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2478 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_6126_1_2478 P)

omit hL in
theorem ec47247_6126_1_2485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2478 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2478 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_2478 P)

omit hL in
theorem ec47247_6126_1_2486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2478 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2478 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2478 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_6126_1_2478 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2494 :
    Nat :=
  Nat.add ec47247_6126_1_2283 ec47247_6126_1_2304

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2502 :
    Nat :=
  Nat.add ec47247_6126_1_2220 ec47247_6126_1_2343

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2508 :
    Nat :=
  Nat.add ec47247_6126_1_2338 ec47247_6126_1_2257

omit hL in
theorem ec47247_6126_1_2517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2173 P) ec47247_6126_1_140 (ec47247_6126_1_1869 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2203 P ec47247_6126_1_140 (ec47247_6126_1_1668 P) (ec47247_6126_1_1869 P) (ec47247_6126_1_2200 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2537 :
    Nat :=
  Nat.add ec47247_6126_1_2255 ec47247_6126_1_2431

omit hL in
theorem ec47247_6126_1_2539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2017 P) ec47247_6126_1_13 (ec47247_6126_1_1572 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2068 P ec47247_6126_1_13 (ec47247_6126_1_155 P) (ec47247_6126_1_1572 P) (ec47247_6126_1_2439 P)

omit hL in
theorem ec47247_6126_1_2541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1668 P) (ec47247_6126_1_1717 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_215 P (ec47247_6126_1_1437 P) (ec47247_6126_1_1331 P) (ec47247_6126_1_1668 P) (ec47247_6126_1_1717 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec47247_6126_1_1668 P)) (ec47247_6126_1_216 P (ec47247_6126_1_155 P) (ec47247_6126_1_1197 P) (ec47247_6126_1_691 P) (ec47247_6126_1_1455 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec47247_6126_1_691 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec47247_6126_1_1455 P))) (ec47247_6126_1_1335 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2552 :
    Nat :=
  Nat.add ec47247_6126_1_2249 ec47247_6126_1_2467

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2563 :
    Nat :=
  Nat.add ec47247_6126_1_2272 ec47247_6126_1_2470

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2568 :
    Nat :=
  Nat.add ec47247_6126_1_2326 ec47247_6126_1_2461

omit hL in
theorem ec47247_6126_1_2571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44272185776902923959400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44272185776902923959400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44272185776902923959400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_955 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)

omit hL in
theorem ec47247_6126_1_2572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P) ec47247_6126_1_955 (ec47247_6126_1_2562 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)

omit hL in
theorem ec47247_6126_1_2573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44272185776902923959400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44272185776902923959400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44272185776902923959400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_955 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)

omit hL in
theorem ec47247_6126_1_2575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44272185776902923959400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44272185776902923959400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44272185776902923959400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)

omit hL in
theorem ec47247_6126_1_2576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_2574 P)

omit hL in
theorem ec47247_6126_1_2577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_2574 P)

omit hL in
theorem ec47247_6126_1_2578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_2574 P)

omit hL in
theorem ec47247_6126_1_2579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_2574 P)

omit hL in
theorem ec47247_6126_1_2580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_2574 P)

omit hL in
theorem ec47247_6126_1_2581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_6126_1_2574 P)

omit hL in
theorem ec47247_6126_1_2582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_6126_1_2574 P)

omit hL in
theorem ec47247_6126_1_2583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_2574 P)

omit hL in
theorem ec47247_6126_1_2584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6126_1_2574 P)

omit hL in
theorem ec47247_6126_1_2593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 93038931077541861295676981284) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 93038931077541861295676981284) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 93038931077541861295676981284) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_862 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)

omit hL in
theorem ec47247_6126_1_2594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P) ec47247_6126_1_862 (ec47247_6126_1_2587 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)

omit hL in
theorem ec47247_6126_1_2596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 93038931077541861295676981284) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 93038931077541861295676981284) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 93038931077541861295676981284) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_862 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)

omit hL in
theorem ec47247_6126_1_2597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 93038931077541861295676981284) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 93038931077541861295676981284) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 93038931077541861295676981284) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)

omit hL in
theorem ec47247_6126_1_2598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6126_1_2595 P)

omit hL in
theorem ec47247_6126_1_2600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_2595 P)

omit hL in
theorem ec47247_6126_1_2601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_2595 P)

omit hL in
theorem ec47247_6126_1_2602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_2595 P)

omit hL in
theorem ec47247_6126_1_2603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_2595 P)

omit hL in
theorem ec47247_6126_1_2605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_6126_1_2595 P)

omit hL in
theorem ec47247_6126_1_2606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_2595 P)

omit hL in
theorem ec47247_6126_1_2607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_2595 P)

omit hL in
theorem ec47247_6126_1_2610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1329 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul n ec47247_6126_1_1329) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2583 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1329

omit hL in
theorem ec47247_6126_1_2637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13984853881228243318251780833280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13984853881228243318251780833280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13984853881228243318251780833280) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)

omit hL in
theorem ec47247_6126_1_2638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13984853881228243318251780833280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13984853881228243318251780833280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13984853881228243318251780833280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_962 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)

omit hL in
theorem ec47247_6126_1_2639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13984853881228243318251780833280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13984853881228243318251780833280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13984853881228243318251780833280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_962 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)

omit hL in
theorem ec47247_6126_1_2640 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P) ec47247_6126_1_962 (ec47247_6126_1_2609 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)

omit hL in
theorem ec47247_6126_1_2641 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_2636 P)

omit hL in
theorem ec47247_6126_1_2642 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_2636 P)

omit hL in
theorem ec47247_6126_1_2643 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_2636 P)

omit hL in
theorem ec47247_6126_1_2644 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_2636 P)

omit hL in
theorem ec47247_6126_1_2645 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_2636 P)

omit hL in
theorem ec47247_6126_1_2646 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_6126_1_2636 P)

omit hL in
theorem ec47247_6126_1_2647 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_2636 P)

omit hL in
theorem ec47247_6126_1_2648 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6126_1_2636 P)

omit hL in
theorem ec47247_6126_1_2651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2173 P) ec47247_6126_1_13 (ec47247_6126_1_393 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2203 P ec47247_6126_1_13 (ec47247_6126_1_1768 P) (ec47247_6126_1_393 P) (ec47247_6126_1_2517 P)

omit hL in
theorem ec47247_6126_1_2652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) ec47247_6126_1_177 ec47247_6126_1_1025 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec47247_6126_1_177) (Nat.mul n ec47247_6126_1_1025) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2647 P ec47247_6126_1_177 ec47247_6126_1_1025

omit hL in
theorem ec47247_6126_1_2654 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) ec47247_6126_1_739 ec47247_6126_1_1074 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec47247_6126_1_739) (Nat.mul n ec47247_6126_1_1074) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2647 P ec47247_6126_1_739 ec47247_6126_1_1074

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2661 :
    Nat :=
  Nat.add ec47247_6126_1_2459 ec47247_6126_1_2502

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2666 :
    Nat :=
  Nat.add ec47247_6126_1_2494 ec47247_6126_1_2508

omit hL in
theorem ec47247_6126_1_2670 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P) ec47247_6126_1_782 (ec47247_6126_1_2328 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2404 P ec47247_6126_1_782 (ec47247_6126_1_770 P) (ec47247_6126_1_2328 P) (ec47247_6126_1_2405 P)

omit hL in
theorem ec47247_6126_1_2710 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P) ec47247_6126_1_740 (ec47247_6126_1_2436 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2474 P ec47247_6126_1_740 (ec47247_6126_1_964 P) (ec47247_6126_1_2436 P) (ec47247_6126_1_2476 P)

omit hL in
theorem ec47247_6126_1_2757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P)) (ec47247_6126_1_235 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_825 ec47247_6126_1_761) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2402 P ec47247_6126_1_761 (ec47247_6126_1_235 P) (ec47247_6126_1_2294 P) (ec47247_6126_1_2670 P)

omit hL in
theorem ec47247_6126_1_2758 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P) ec47247_6126_1_761 (ec47247_6126_1_2294 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2404 P ec47247_6126_1_761 (ec47247_6126_1_235 P) (ec47247_6126_1_2294 P) (ec47247_6126_1_2670 P)

omit hL in
theorem ec47247_6126_1_2764 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P) ec47247_6126_1_936 (ec47247_6126_1_2543 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2575 P ec47247_6126_1_936 (ec47247_6126_1_964 P) (ec47247_6126_1_2543 P) (ec47247_6126_1_2572 P)

omit hL in
theorem ec47247_6126_1_2768 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P) ec47247_6126_1_714 (ec47247_6126_1_2429 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2474 P ec47247_6126_1_714 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_2429 P) (ec47247_6126_1_2710 P)

omit hL in
theorem ec47247_6126_1_2769 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_788 ec47247_6126_1_714) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2477 P ec47247_6126_1_714 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_2429 P) (ec47247_6126_1_2710 P)

omit hL in
theorem ec47247_6126_1_2770 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P) ec47247_6126_1_702 (ec47247_6126_1_2254 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2404 P ec47247_6126_1_702 (ec47247_6126_1_92 P) (ec47247_6126_1_2254 P) (ec47247_6126_1_2758 P)

omit hL in
theorem ec47247_6126_1_2772 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P) ec47247_6126_1_854 (ec47247_6126_1_2550 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2597 P ec47247_6126_1_854 (ec47247_6126_1_1197 P) (ec47247_6126_1_2550 P) (ec47247_6126_1_2594 P)

omit hL in
theorem ec47247_6126_1_2773 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)) (ec47247_6126_1_1197 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_862 ec47247_6126_1_854) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2593 P ec47247_6126_1_854 (ec47247_6126_1_1197 P) (ec47247_6126_1_2550 P) (ec47247_6126_1_2594 P)

omit hL in
theorem ec47247_6126_1_2775 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P) ec47247_6126_1_931 (ec47247_6126_1_2565 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2637 P ec47247_6126_1_931 (ec47247_6126_1_964 P) (ec47247_6126_1_2565 P) (ec47247_6126_1_2640 P)

omit hL in
theorem ec47247_6126_1_2780 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P) ec47247_6126_1_685 (ec47247_6126_1_2212 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2404 P ec47247_6126_1_685 ec47247_6126_1_103 (ec47247_6126_1_2212 P) (ec47247_6126_1_2770 P)

omit hL in
theorem ec47247_6126_1_2783 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P) ec47247_6126_1_673 (ec47247_6126_1_2391 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2474 P ec47247_6126_1_673 (ec47247_6126_1_98 P) (ec47247_6126_1_2391 P) (ec47247_6126_1_2768 P)

omit hL in
theorem ec47247_6126_1_2787 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P) ec47247_6126_1_602 (ec47247_6126_1_2115 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2404 P ec47247_6126_1_602 (ec47247_6126_1_823 P) (ec47247_6126_1_2115 P) (ec47247_6126_1_2780 P)

omit hL in
theorem ec47247_6126_1_2790 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P) ec47247_6126_1_883 (ec47247_6126_1_2535 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2575 P ec47247_6126_1_883 (ec47247_6126_1_98 P) (ec47247_6126_1_2535 P) (ec47247_6126_1_2764 P)

omit hL in
theorem ec47247_6126_1_2793 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P) ec47247_6126_1_807 (ec47247_6126_1_2516 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2597 P ec47247_6126_1_807 (ec47247_6126_1_1768 P) (ec47247_6126_1_2516 P) (ec47247_6126_1_2772 P)

omit hL in
theorem ec47247_6126_1_2794 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P) ec47247_6126_1_521 (ec47247_6126_1_1877 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2404 P ec47247_6126_1_521 ec47247_6126_1_869 (ec47247_6126_1_1877 P) (ec47247_6126_1_2787 P)

omit hL in
theorem ec47247_6126_1_2797 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P) ec47247_6126_1_631 (ec47247_6126_1_2340 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2474 P ec47247_6126_1_631 (ec47247_6126_1_732 P) (ec47247_6126_1_2340 P) (ec47247_6126_1_2783 P)

omit hL in
theorem ec47247_6126_1_2800 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P) ec47247_6126_1_885 (ec47247_6126_1_2554 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2637 P ec47247_6126_1_885 (ec47247_6126_1_235 P) (ec47247_6126_1_2554 P) (ec47247_6126_1_2775 P)

omit hL in
theorem ec47247_6126_1_2804 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P) ec47247_6126_1_440 (ec47247_6126_1_1762 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2404 P ec47247_6126_1_440 ec47247_6126_1_91 (ec47247_6126_1_1762 P) (ec47247_6126_1_2794 P)

omit hL in
theorem ec47247_6126_1_2809 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P) ec47247_6126_1_585 (ec47247_6126_1_2298 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2474 P ec47247_6126_1_585 (ec47247_6126_1_1038 P) (ec47247_6126_1_2298 P) (ec47247_6126_1_2797 P)

omit hL in
theorem ec47247_6126_1_2810 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P) ec47247_6126_1_357 (ec47247_6126_1_1619 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2404 P ec47247_6126_1_357 ec47247_6126_1_100 (ec47247_6126_1_1619 P) (ec47247_6126_1_2804 P)

omit hL in
theorem ec47247_6126_1_2811 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P) ec47247_6126_1_833 (ec47247_6126_1_2509 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2575 P ec47247_6126_1_833 (ec47247_6126_1_1038 P) (ec47247_6126_1_2509 P) (ec47247_6126_1_2790 P)

omit hL in
theorem ec47247_6126_1_2815 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P) ec47247_6126_1_749 (ec47247_6126_1_2510 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2597 P ec47247_6126_1_749 (ec47247_6126_1_98 P) (ec47247_6126_1_2510 P) (ec47247_6126_1_2793 P)

omit hL in
theorem ec47247_6126_1_2818 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_739) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_825 ec47247_6126_1_211) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2406 P ec47247_6126_1_211 ec47247_6126_1_739 (ec47247_6126_1_982 P) (ec47247_6126_1_2810 P)

omit hL in
theorem ec47247_6126_1_2819 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P) ec47247_6126_1_211 (ec47247_6126_1_982 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2404 P ec47247_6126_1_211 ec47247_6126_1_739 (ec47247_6126_1_982 P) (ec47247_6126_1_2810 P)

omit hL in
theorem ec47247_6126_1_2823 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P) ec47247_6126_1_488 (ec47247_6126_1_2225 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2474 P ec47247_6126_1_488 (ec47247_6126_1_947 P) (ec47247_6126_1_2225 P) (ec47247_6126_1_2809 P)

omit hL in
theorem ec47247_6126_1_2824 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P) ec47247_6126_1_836 (ec47247_6126_1_2547 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2637 P ec47247_6126_1_836 (ec47247_6126_1_98 P) (ec47247_6126_1_2547 P) (ec47247_6126_1_2800 P)

omit hL in
theorem ec47247_6126_1_2825 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P) ec47247_6126_1_112 (ec47247_6126_1_737 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2404 P ec47247_6126_1_112 ec47247_6126_1_101 (ec47247_6126_1_737 P) (ec47247_6126_1_2819 P)

omit hL in
theorem ec47247_6126_1_2827 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P) ec47247_6126_1_5 (ec47247_6126_1_401 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2404 P ec47247_6126_1_5 ec47247_6126_1_177 (ec47247_6126_1_401 P) (ec47247_6126_1_2825 P)

omit hL in
theorem ec47247_6126_1_2830 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P) ec47247_6126_1_793 (ec47247_6126_1_2462 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2575 P ec47247_6126_1_793 (ec47247_6126_1_1237 P) (ec47247_6126_1_2462 P) (ec47247_6126_1_2811 P)

omit hL in
theorem ec47247_6126_1_2831 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P) ec47247_6126_1_325 (ec47247_6126_1_2094 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2474 P ec47247_6126_1_325 (ec47247_6126_1_1237 P) (ec47247_6126_1_2094 P) (ec47247_6126_1_2823 P)

omit hL in
theorem ec47247_6126_1_2832 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P) ec47247_6126_1_723 (ec47247_6126_1_2471 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2597 P ec47247_6126_1_723 (ec47247_6126_1_893 P) (ec47247_6126_1_2471 P) (ec47247_6126_1_2815 P)

omit hL in
theorem ec47247_6126_1_2833 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P) ec47247_6126_1_199 (ec47247_6126_1_1923 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2474 P ec47247_6126_1_199 ec47247_6126_1_739 (ec47247_6126_1_1923 P) (ec47247_6126_1_2831 P)

omit hL in
theorem ec47247_6126_1_2835 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P) ec47247_6126_1_794 (ec47247_6126_1_2533 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2637 P ec47247_6126_1_794 (ec47247_6126_1_1038 P) (ec47247_6126_1_2533 P) (ec47247_6126_1_2824 P)

omit hL in
theorem ec47247_6126_1_2843 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P) ec47247_6126_1_760 (ec47247_6126_1_2443 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2575 P ec47247_6126_1_760 (ec47247_6126_1_766 P) (ec47247_6126_1_2443 P) (ec47247_6126_1_2830 P)

omit hL in
theorem ec47247_6126_1_2844 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P) ec47247_6126_1_106 (ec47247_6126_1_1592 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2474 P ec47247_6126_1_106 (ec47247_6126_1_1035 P) (ec47247_6126_1_1592 P) (ec47247_6126_1_2833 P)

omit hL in
theorem ec47247_6126_1_2845 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P) ec47247_6126_1_683 (ec47247_6126_1_2450 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2597 P ec47247_6126_1_683 (ec47247_6126_1_956 P) (ec47247_6126_1_2450 P) (ec47247_6126_1_2832 P)

omit hL in
theorem ec47247_6126_1_2846 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P) ec47247_6126_1_46 (ec47247_6126_1_1357 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2474 P ec47247_6126_1_46 ec47247_6126_1_177 (ec47247_6126_1_1357 P) (ec47247_6126_1_2844 P)

omit hL in
theorem ec47247_6126_1_2847 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P)) ec47247_6126_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_788 ec47247_6126_1_46) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2477 P ec47247_6126_1_46 ec47247_6126_1_177 (ec47247_6126_1_1357 P) (ec47247_6126_1_2844 P)

omit hL in
theorem ec47247_6126_1_2849 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P) ec47247_6126_1_759 (ec47247_6126_1_2503 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2637 P ec47247_6126_1_759 (ec47247_6126_1_1237 P) (ec47247_6126_1_2503 P) (ec47247_6126_1_2835 P)

omit hL in
theorem ec47247_6126_1_2850 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P) ec47247_6126_1_722 (ec47247_6126_1_2397 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2575 P ec47247_6126_1_722 (ec47247_6126_1_830 P) (ec47247_6126_1_2397 P) (ec47247_6126_1_2843 P)

omit hL in
theorem ec47247_6126_1_2851 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)) (ec47247_6126_1_2073 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_862 ec47247_6126_1_643) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2593 P ec47247_6126_1_643 (ec47247_6126_1_2073 P) (ec47247_6126_1_2314 P) (ec47247_6126_1_2845 P)

omit hL in
theorem ec47247_6126_1_2852 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P) ec47247_6126_1_643 (ec47247_6126_1_2314 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2597 P ec47247_6126_1_643 (ec47247_6126_1_2073 P) (ec47247_6126_1_2314 P) (ec47247_6126_1_2845 P)

omit hL in
theorem ec47247_6126_1_2857 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P) ec47247_6126_1_671 (ec47247_6126_1_2321 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2575 P ec47247_6126_1_671 (ec47247_6126_1_1511 P) (ec47247_6126_1_2321 P) (ec47247_6126_1_2850 P)

omit hL in
theorem ec47247_6126_1_2858 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P) ec47247_6126_1_708 (ec47247_6126_1_2465 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2637 P ec47247_6126_1_708 (ec47247_6126_1_893 P) (ec47247_6126_1_2465 P) (ec47247_6126_1_2849 P)

omit hL in
theorem ec47247_6126_1_2861 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P) ec47247_6126_1_546 (ec47247_6126_1_2227 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2597 P ec47247_6126_1_546 (ec47247_6126_1_1193 P) (ec47247_6126_1_2227 P) (ec47247_6126_1_2852 P)

omit hL in
theorem ec47247_6126_1_2862 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P) ec47247_6126_1_632 (ec47247_6126_1_2300 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2575 P ec47247_6126_1_632 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_2300 P) (ec47247_6126_1_2857 P)

omit hL in
theorem ec47247_6126_1_2863 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_955 ec47247_6126_1_632) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2571 P ec47247_6126_1_632 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_2300 P) (ec47247_6126_1_2857 P)

omit hL in
theorem ec47247_6126_1_2867 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P) ec47247_6126_1_438 (ec47247_6126_1_2190 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2597 P ec47247_6126_1_438 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_2190 P) (ec47247_6126_1_2861 P)

omit hL in
theorem ec47247_6126_1_2868 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_862 ec47247_6126_1_438) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2593 P ec47247_6126_1_438 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_2190 P) (ec47247_6126_1_2861 P)

omit hL in
theorem ec47247_6126_1_2869 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) (ec47247_6126_1_956 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_962 ec47247_6126_1_651) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2639 P ec47247_6126_1_651 (ec47247_6126_1_956 P) (ec47247_6126_1_2441 P) (ec47247_6126_1_2858 P)

omit hL in
theorem ec47247_6126_1_2870 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P) ec47247_6126_1_651 (ec47247_6126_1_2441 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2637 P ec47247_6126_1_651 (ec47247_6126_1_956 P) (ec47247_6126_1_2441 P) (ec47247_6126_1_2858 P)

omit hL in
theorem ec47247_6126_1_2871 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_956 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_962 ec47247_6126_1_651) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2638 P ec47247_6126_1_651 (ec47247_6126_1_956 P) (ec47247_6126_1_2441 P) (ec47247_6126_1_2858 P)

omit hL in
theorem ec47247_6126_1_2872 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.mul (Nat.succ (nat_lit 5721599)) ec47247_6126_1_1694) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2416 P ec47247_6126_1_1694 Bool.false (nat_lit 5721599) (ec47247_6126_1_2423 P ec47247_6126_1_739 ec47247_6126_1_100 ec47247_6126_1_1012 ec47247_6126_1_1048 (ec47247_6126_1_2818 P) (ec47247_6126_1_2402 P ec47247_6126_1_357 ec47247_6126_1_100 (ec47247_6126_1_1619 P) (ec47247_6126_1_2804 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))

omit hL in
theorem ec47247_6126_1_2875 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2478 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1035 P) (ec47247_6126_1_98 P)) (Nat.add ec47247_6126_1_901 ec47247_6126_1_1225) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2486 P (ec47247_6126_1_1035 P) (ec47247_6126_1_98 P) ec47247_6126_1_901 ec47247_6126_1_1225 (ec47247_6126_1_2477 P ec47247_6126_1_106 (ec47247_6126_1_1035 P) (ec47247_6126_1_1592 P) (ec47247_6126_1_2833 P)) (ec47247_6126_1_2477 P ec47247_6126_1_673 (ec47247_6126_1_98 P) (ec47247_6126_1_2391 P) (ec47247_6126_1_2768 P))

omit hL in
theorem ec47247_6126_1_2878 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec47247_6126_1_1768 P))) (Nat.mul (nat_lit 2) ec47247_6126_1_1408) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (Nat.add (Nat.add ec47247_6126_1_2537 ec47247_6126_1_2568) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec47247_6126_1_1408) ec47247_6126_1_1251)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)) (Nat.add ec47247_6126_1_2537 ec47247_6126_1_2568) s → @LE.le.{0} Real Real.instLE (ec47247_6126_1_2073 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec47247_6126_1_1768 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P) (Nat.add ec47247_6126_1_2537 ec47247_6126_1_2568) (ec47247_6126_1_2073 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec47247_6126_1_1768 P)) ec47247_6126_1_1251 (Nat.mul (nat_lit 2) ec47247_6126_1_1408) (ec47247_6126_1_2851 P)

omit hL in
theorem ec47247_6126_1_2879 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 8) ec47247_6126_1_1329) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2610 P (nat_lit 8) (ec47247_6126_1_2863 P)

omit hL in
theorem ec47247_6126_1_2880 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 380) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 380) ec47247_6126_1_1332) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2579 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1332 (nat_lit 380) (ec47247_6126_1_2573 P ec47247_6126_1_632 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_2300 P) (ec47247_6126_1_2857 P))

omit hL in
theorem ec47247_6126_1_2881 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 360) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 360) ec47247_6126_1_1329) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2610 P (nat_lit 360) (ec47247_6126_1_2863 P)

omit hL in
theorem ec47247_6126_1_2887 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_6126_1_2022) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2641 P ec47247_6126_1_2022 Bool.false (nat_lit 19660799) (ec47247_6126_1_2648 P (ec47247_6126_1_964 P) (ec47247_6126_1_1038 P) ec47247_6126_1_1605 ec47247_6126_1_1472 (ec47247_6126_1_2638 P ec47247_6126_1_931 (ec47247_6126_1_964 P) (ec47247_6126_1_2565 P) (ec47247_6126_1_2640 P)) (ec47247_6126_1_2639 P ec47247_6126_1_794 (ec47247_6126_1_1038 P) (ec47247_6126_1_2533 P) (ec47247_6126_1_2824 P)) (ec47247_6126_1_996 P))

omit hL in
theorem ec47247_6126_1_2891 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P) ec47247_6126_1_565 (ec47247_6126_1_2243 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2575 P ec47247_6126_1_565 (ec47247_6126_1_732 P) (ec47247_6126_1_2243 P) (ec47247_6126_1_2862 P)

omit hL in
theorem ec47247_6126_1_2892 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) (ec47247_6126_1_732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_955 ec47247_6126_1_565) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2571 P ec47247_6126_1_565 (ec47247_6126_1_732 P) (ec47247_6126_1_2243 P) (ec47247_6126_1_2862 P)

omit hL in
theorem ec47247_6126_1_2893 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_732 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_955 ec47247_6126_1_565) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2573 P ec47247_6126_1_565 (ec47247_6126_1_732 P) (ec47247_6126_1_2243 P) (ec47247_6126_1_2862 P)

omit hL in
theorem ec47247_6126_1_2895 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) ec47247_6126_1_1820 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add ec47247_6126_1_1711 ec47247_6126_1_1820) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2424 P ec47247_6126_1_1711 ec47247_6126_1_1820 Bool.false Bool.false (ec47247_6126_1_2872 P)

omit hL in
theorem ec47247_6126_1_2899 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 10000) ec47247_6126_1_1144) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2600 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1144 (nat_lit 10000) (ec47247_6126_1_2596 P ec47247_6126_1_438 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_2190 P) (ec47247_6126_1_2861 P))

omit hL in
theorem ec47247_6126_1_2900 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 380) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 380) ec47247_6126_1_1142) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2601 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1142 (nat_lit 380) (ec47247_6126_1_2868 P)

omit hL in
theorem ec47247_6126_1_2902 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P) ec47247_6126_1_384 (ec47247_6126_1_2121 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2597 P ec47247_6126_1_384 (ec47247_6126_1_732 P) (ec47247_6126_1_2121 P) (ec47247_6126_1_2867 P)

omit hL in
theorem ec47247_6126_1_2903 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_732 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_862 ec47247_6126_1_384) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2596 P ec47247_6126_1_384 (ec47247_6126_1_732 P) (ec47247_6126_1_2121 P) (ec47247_6126_1_2867 P)

omit hL in
theorem ec47247_6126_1_2904 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)) (ec47247_6126_1_732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_862 ec47247_6126_1_384) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2593 P ec47247_6126_1_384 (ec47247_6126_1_732 P) (ec47247_6126_1_2121 P) (ec47247_6126_1_2867 P)

omit hL in
theorem ec47247_6126_1_2908 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (ec47247_6126_1_98 P) ec47247_6126_1_1545 → @LE.le.{0} Real Real.instLE (ec47247_6126_1_956 P) (ec47247_6126_1_98 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1392 ec47247_6126_1_1545) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2644 P (ec47247_6126_1_956 P) (ec47247_6126_1_98 P) ec47247_6126_1_1392 ec47247_6126_1_1545 (ec47247_6126_1_2871 P)

omit hL in
theorem ec47247_6126_1_2914 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_95 P))) ec47247_6126_1_1365 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec47247_6126_1_2574 P) (ec47247_6126_1_95 P) ec47247_6126_1_1365 (ec47247_6126_1_2881 P)

omit hL in
theorem ec47247_6126_1_2920 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P) ec47247_6126_1_638 (ec47247_6126_1_2433 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2637 P ec47247_6126_1_638 (ec47247_6126_1_126 P) (ec47247_6126_1_2433 P) (ec47247_6126_1_2870 P)

omit hL in
theorem ec47247_6126_1_2921 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_126 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_962 ec47247_6126_1_638) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2638 P ec47247_6126_1_638 (ec47247_6126_1_126 P) (ec47247_6126_1_2433 P) (ec47247_6126_1_2870 P)

omit hL in
theorem ec47247_6126_1_2922 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) (ec47247_6126_1_126 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_962 ec47247_6126_1_638) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2639 P ec47247_6126_1_638 (ec47247_6126_1_126 P) (ec47247_6126_1_2433 P) (ec47247_6126_1_2870 P)

omit hL in
theorem ec47247_6126_1_2929 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1329 → @LE.le.{0} Real Real.instLE (ec47247_6126_1_732 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1297 ec47247_6126_1_1329) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2580 P (ec47247_6126_1_732 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1297 ec47247_6126_1_1329 (ec47247_6126_1_2893 P)

omit hL in
theorem ec47247_6126_1_2930 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_92 P) ec47247_6126_1_790) (ec47247_6126_1_823 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add ec47247_6126_1_1789 ec47247_6126_1_1188) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2415 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_92 P) ec47247_6126_1_790) (ec47247_6126_1_823 P) ec47247_6126_1_1789 ec47247_6126_1_1188 (ec47247_6126_1_2425 P (ec47247_6126_1_92 P) ec47247_6126_1_790 ec47247_6126_1_1311 ec47247_6126_1_1064 (ec47247_6126_1_2406 P ec47247_6126_1_702 (ec47247_6126_1_92 P) (ec47247_6126_1_2254 P) (ec47247_6126_1_2758 P)) (ec47247_6126_1_2448 P (nat_lit 3) (ec47247_6126_1_2818 P))) (ec47247_6126_1_2402 P ec47247_6126_1_602 (ec47247_6126_1_823 P) (ec47247_6126_1_2115 P) (ec47247_6126_1_2780 P))

omit hL in
theorem ec47247_6126_1_2931 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P) ec47247_6126_1_409 (ec47247_6126_1_2145 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2575 P ec47247_6126_1_409 (ec47247_6126_1_947 P) (ec47247_6126_1_2145 P) (ec47247_6126_1_2891 P)

omit hL in
theorem ec47247_6126_1_2932 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) (ec47247_6126_1_947 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_955 ec47247_6126_1_409) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2571 P ec47247_6126_1_409 (ec47247_6126_1_947 P) (ec47247_6126_1_2145 P) (ec47247_6126_1_2891 P)

omit hL in
theorem ec47247_6126_1_2933 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_947 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_955 ec47247_6126_1_409) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2573 P ec47247_6126_1_409 (ec47247_6126_1_947 P) (ec47247_6126_1_2145 P) (ec47247_6126_1_2891 P)

omit hL in
theorem ec47247_6126_1_2942 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_99 P))) ec47247_6126_1_1206 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec47247_6126_1_2595 P) (ec47247_6126_1_99 P) ec47247_6126_1_1206 (ec47247_6126_1_2900 P)

omit hL in
theorem ec47247_6126_1_2943 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_276 ec47247_6126_1_778 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add ec47247_6126_1_974 ec47247_6126_1_1053) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2413 P ec47247_6126_1_276 ec47247_6126_1_778 ec47247_6126_1_974 ec47247_6126_1_1053 (ec47247_6126_1_2414 P ec47247_6126_1_177 ec47247_6126_1_903 (nat_lit 69) (ec47247_6126_1_2406 P ec47247_6126_1_5 ec47247_6126_1_177 (ec47247_6126_1_401 P) (ec47247_6126_1_2825 P))) (ec47247_6126_1_2417 P ec47247_6126_1_739 ec47247_6126_1_1018 (nat_lit 100) (ec47247_6126_1_2402 P ec47247_6126_1_211 ec47247_6126_1_739 (ec47247_6126_1_982 P) (ec47247_6126_1_2810 P)))

omit hL in
theorem ec47247_6126_1_2944 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add ec47247_6126_1_974 ec47247_6126_1_1053) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2943 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit hL in
theorem ec47247_6126_1_2948 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (ec47247_6126_1_893 P) ec47247_6126_1_1345 → @Eq.{1} Real (ec47247_6126_1_893 P) (ec47247_6126_1_94 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1207 ec47247_6126_1_1345) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2598 P (ec47247_6126_1_94 P) (ec47247_6126_1_893 P) ec47247_6126_1_1207 ec47247_6126_1_1345 (ec47247_6126_1_2899 P)

omit hL in
theorem ec47247_6126_1_2950 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1142 → @LE.le.{0} Real Real.instLE (ec47247_6126_1_732 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1122 ec47247_6126_1_1142) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2603 P (ec47247_6126_1_732 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1122 ec47247_6126_1_1142 (ec47247_6126_1_2903 P)

omit hL in
theorem ec47247_6126_1_2951 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_947 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_862 ec47247_6126_1_213) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2596 P ec47247_6126_1_213 (ec47247_6126_1_947 P) (ec47247_6126_1_1924 P) (ec47247_6126_1_2902 P)

omit hL in
theorem ec47247_6126_1_2952 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P) ec47247_6126_1_213 (ec47247_6126_1_1924 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2597 P ec47247_6126_1_213 (ec47247_6126_1_947 P) (ec47247_6126_1_1924 P) (ec47247_6126_1_2902 P)

omit hL in
theorem ec47247_6126_1_2953 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)) (ec47247_6126_1_947 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_862 ec47247_6126_1_213) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2593 P ec47247_6126_1_213 (ec47247_6126_1_947 P) (ec47247_6126_1_1924 P) (ec47247_6126_1_2902 P)

omit hL in
theorem ec47247_6126_1_2958 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (ec47247_6126_1_964 P) ec47247_6126_1_1609 → @Eq.{1} Real (ec47247_6126_1_964 P) (ec47247_6126_1_118 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1365 ec47247_6126_1_1609) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2584 P (ec47247_6126_1_118 P) (ec47247_6126_1_964 P) ec47247_6126_1_1365 ec47247_6126_1_1609 (ec47247_6126_1_2914 P)

omit hL in
theorem ec47247_6126_1_2959 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.mul (Nat.succ (nat_lit 190070)) ec47247_6126_1_1676) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2416 P ec47247_6126_1_1676 Bool.true (nat_lit 190070) (ec47247_6126_1_2944 P)

omit hL in
theorem ec47247_6126_1_2960 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec47247_6126_1_126 P))) (Nat.mul (nat_lit 300) ec47247_6126_1_1325) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2643 P (ec47247_6126_1_126 P) ec47247_6126_1_1325 (nat_lit 300) (ec47247_6126_1_2921 P)

omit hL in
theorem ec47247_6126_1_2971 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (ec47247_6126_1_134 P) ec47247_6126_1_1377 → @Eq.{1} Real (ec47247_6126_1_947 P) (ec47247_6126_1_134 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1262 ec47247_6126_1_1377) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2582 P (ec47247_6126_1_947 P) (ec47247_6126_1_134 P) ec47247_6126_1_1262 ec47247_6126_1_1377 (ec47247_6126_1_2933 P)

omit hL in
theorem ec47247_6126_1_2972 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_255 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_955 ec47247_6126_1_391) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2573 P ec47247_6126_1_391 (ec47247_6126_1_255 P) (ec47247_6126_1_2096 P) (ec47247_6126_1_2931 P)

omit hL in
theorem ec47247_6126_1_2973 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P) ec47247_6126_1_391 (ec47247_6126_1_2096 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2575 P ec47247_6126_1_391 (ec47247_6126_1_255 P) (ec47247_6126_1_2096 P) (ec47247_6126_1_2931 P)

omit hL in
theorem ec47247_6126_1_2974 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) (ec47247_6126_1_255 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_955 ec47247_6126_1_391) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2571 P ec47247_6126_1_391 (ec47247_6126_1_255 P) (ec47247_6126_1_2096 P) (ec47247_6126_1_2931 P)

omit hL in
theorem ec47247_6126_1_2977 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) (ec47247_6126_1_770 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_962 ec47247_6126_1_534) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2639 P ec47247_6126_1_534 (ec47247_6126_1_770 P) (ec47247_6126_1_2382 P) (ec47247_6126_1_2920 P)

omit hL in
theorem ec47247_6126_1_2978 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P) ec47247_6126_1_534 (ec47247_6126_1_2382 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2637 P ec47247_6126_1_534 (ec47247_6126_1_770 P) (ec47247_6126_1_2382 P) (ec47247_6126_1_2920 P)

omit hL in
theorem ec47247_6126_1_2979 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_770 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_962 ec47247_6126_1_534) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2638 P ec47247_6126_1_534 (ec47247_6126_1_770 P) (ec47247_6126_1_2382 P) (ec47247_6126_1_2920 P)

omit hL in
theorem ec47247_6126_1_2980 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1038 P) (ec47247_6126_1_98 P))) (Nat.add ec47247_6126_1_1486 ec47247_6126_1_1522) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_6126_1_2636 P) (ec47247_6126_1_1038 P) (ec47247_6126_1_98 P) ec47247_6126_1_1486 ec47247_6126_1_1522 (ec47247_6126_1_2638 P ec47247_6126_1_794 (ec47247_6126_1_1038 P) (ec47247_6126_1_2533 P) (ec47247_6126_1_2824 P)) (ec47247_6126_1_2638 P ec47247_6126_1_836 (ec47247_6126_1_98 P) (ec47247_6126_1_2547 P) (ec47247_6126_1_2800 P))

omit hL in
theorem ec47247_6126_1_2981 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (ec47247_6126_1_947 P) ec47247_6126_1_1058 → @Eq.{1} Real (ec47247_6126_1_947 P) (ec47247_6126_1_134 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1206 ec47247_6126_1_1058) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2598 P (ec47247_6126_1_134 P) (ec47247_6126_1_947 P) ec47247_6126_1_1206 ec47247_6126_1_1058 (ec47247_6126_1_2942 P)

omit hL in
theorem ec47247_6126_1_2985 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1035 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_862 ec47247_6126_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2596 P ec47247_6126_1_124 (ec47247_6126_1_1035 P) (ec47247_6126_1_1594 P) (ec47247_6126_1_2952 P)

omit hL in
theorem ec47247_6126_1_2986 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P) ec47247_6126_1_124 (ec47247_6126_1_1594 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2597 P ec47247_6126_1_124 (ec47247_6126_1_1035 P) (ec47247_6126_1_1594 P) (ec47247_6126_1_2952 P)

omit hL in
theorem ec47247_6126_1_2987 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)) (ec47247_6126_1_1035 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_862 ec47247_6126_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2593 P ec47247_6126_1_124 (ec47247_6126_1_1035 P) (ec47247_6126_1_1594 P) (ec47247_6126_1_2952 P)

omit hL in
theorem ec47247_6126_1_2988 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_956 P) (ec47247_6126_1_98 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1294 ec47247_6126_1_1388) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2603 P (ec47247_6126_1_956 P) (ec47247_6126_1_98 P) ec47247_6126_1_1294 ec47247_6126_1_1388 (ec47247_6126_1_2596 P ec47247_6126_1_683 (ec47247_6126_1_956 P) (ec47247_6126_1_2450 P) (ec47247_6126_1_2832 P)) (ec47247_6126_1_2593 P ec47247_6126_1_749 (ec47247_6126_1_98 P) (ec47247_6126_1_2510 P) (ec47247_6126_1_2793 P))

omit hL in
theorem ec47247_6126_1_2990 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (ec47247_6126_1_1035 P) ec47247_6126_1_1013 → @Eq.{1} Real (ec47247_6126_1_1035 P) (ec47247_6126_1_947 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1047 ec47247_6126_1_1013) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2598 P (ec47247_6126_1_947 P) (ec47247_6126_1_1035 P) ec47247_6126_1_1047 ec47247_6126_1_1013 (ec47247_6126_1_2951 P)

omit hL in
theorem ec47247_6126_1_2991 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1294 ec47247_6126_1_1388) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2988 P (ec47247_6126_1_1662 P)

omit hL in
theorem ec47247_6126_1_2996 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_766 P)) (ec47247_6126_1_991 ec47247_6126_1_760) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 44272185776902923959400) ec47247_6126_1_955 (Nat.add (Nat.add ec47247_6126_1_2563 ec47247_6126_1_2661) (Nat.mul (Nat.succ n) (Nat.add (ec47247_6126_1_991 ec47247_6126_1_760) (Nat.mul (nat_lit 8) ec47247_6126_1_1329))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) (Nat.add ec47247_6126_1_2563 ec47247_6126_1_2661) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec47247_6126_1_766 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P) (Nat.add ec47247_6126_1_2563 ec47247_6126_1_2661) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec47247_6126_1_766 P) (Nat.mul (nat_lit 8) ec47247_6126_1_1329) (ec47247_6126_1_991 ec47247_6126_1_760) (ec47247_6126_1_2879 P)

omit hL in
theorem ec47247_6126_1_3000 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (ec47247_6126_1_770 P) ec47247_6126_1_1317 → @Eq.{1} Real (ec47247_6126_1_770 P) (ec47247_6126_1_247 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1372 ec47247_6126_1_1317) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2648 P (ec47247_6126_1_247 P) (ec47247_6126_1_770 P) ec47247_6126_1_1372 ec47247_6126_1_1317 (ec47247_6126_1_2960 P)

omit hL in
theorem ec47247_6126_1_3020 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (ec47247_6126_1_830 P) ec47247_6126_1_1400 → @LE.le.{0} Real Real.instLE (ec47247_6126_1_255 P) (ec47247_6126_1_830 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1211 ec47247_6126_1_1400) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2580 P (ec47247_6126_1_255 P) (ec47247_6126_1_830 P) ec47247_6126_1_1211 ec47247_6126_1_1400 (ec47247_6126_1_2972 P)

omit hL in
theorem ec47247_6126_1_3021 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (ec47247_6126_1_1244 P) ec47247_6126_1_1052 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_255 P) (ec47247_6126_1_1244 P)) (Nat.add ec47247_6126_1_1220 ec47247_6126_1_1052) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2581 P (ec47247_6126_1_255 P) (ec47247_6126_1_1244 P) ec47247_6126_1_1220 ec47247_6126_1_1052 (ec47247_6126_1_2974 P)

omit hL in
theorem ec47247_6126_1_3022 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) ec47247_6126_1_739 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_955 ec47247_6126_1_214) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2571 P ec47247_6126_1_214 ec47247_6126_1_739 (ec47247_6126_1_1927 P) (ec47247_6126_1_2973 P)

omit hL in
theorem ec47247_6126_1_3023 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P) ec47247_6126_1_214 (ec47247_6126_1_1927 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2575 P ec47247_6126_1_214 ec47247_6126_1_739 (ec47247_6126_1_1927 P) (ec47247_6126_1_2973 P)

omit hL in
theorem ec47247_6126_1_3024 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_739) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_955 ec47247_6126_1_214) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2573 P ec47247_6126_1_214 ec47247_6126_1_739 (ec47247_6126_1_1927 P) (ec47247_6126_1_2973 P)

omit hL in
theorem ec47247_6126_1_3026 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_6126_1_770 P))) (Nat.mul (nat_lit 65536) ec47247_6126_1_1307) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2643 P (ec47247_6126_1_770 P) ec47247_6126_1_1307 (nat_lit 65536) (ec47247_6126_1_2979 P)

omit hL in
theorem ec47247_6126_1_3029 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)) (ec47247_6126_1_1244 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_862 ec47247_6126_1_87) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2593 P ec47247_6126_1_87 (ec47247_6126_1_1244 P) ec47247_6126_1_434 (ec47247_6126_1_2986 P)

omit hL in
theorem ec47247_6126_1_3030 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P) ec47247_6126_1_87 ec47247_6126_1_434 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2597 P ec47247_6126_1_87 (ec47247_6126_1_1244 P) ec47247_6126_1_434 (ec47247_6126_1_2986 P)

omit hL in
theorem ec47247_6126_1_3031 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1244 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_862 ec47247_6126_1_87) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2596 P ec47247_6126_1_87 (ec47247_6126_1_1244 P) ec47247_6126_1_434 (ec47247_6126_1_2986 P)

omit hL in
theorem ec47247_6126_1_3032 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (ec47247_6126_1_1237 P) ec47247_6126_1_1434 → @Eq.{1} Real (ec47247_6126_1_1237 P) (ec47247_6126_1_1135 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_2006 ec47247_6126_1_1434) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2648 P (ec47247_6126_1_1135 P) (ec47247_6126_1_1237 P) ec47247_6126_1_2006 ec47247_6126_1_1434 (ec47247_6126_1_2980 P)

omit hL in
theorem ec47247_6126_1_3035 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1783 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_962 ec47247_6126_1_490) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2638 P ec47247_6126_1_490 (ec47247_6126_1_1783 P) (ec47247_6126_1_2274 P) (ec47247_6126_1_2978 P)

omit hL in
theorem ec47247_6126_1_3036 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) (ec47247_6126_1_1783 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_962 ec47247_6126_1_490) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2639 P ec47247_6126_1_490 (ec47247_6126_1_1783 P) (ec47247_6126_1_2274 P) (ec47247_6126_1_2978 P)

omit hL in
theorem ec47247_6126_1_3037 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P) ec47247_6126_1_490 (ec47247_6126_1_2274 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2637 P ec47247_6126_1_490 (ec47247_6126_1_1783 P) (ec47247_6126_1_2274 P) (ec47247_6126_1_2978 P)

omit hL in
theorem ec47247_6126_1_3038 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_98 P)) ec47247_6126_1_1395 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1035 P) (ec47247_6126_1_98 P))) (Nat.add ec47247_6126_1_1028 ec47247_6126_1_1395) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_6126_1_2595 P) (ec47247_6126_1_1035 P) (ec47247_6126_1_98 P) ec47247_6126_1_1028 ec47247_6126_1_1395 (ec47247_6126_1_2985 P)

omit hL in
theorem ec47247_6126_1_3043 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.mul (Nat.succ (nat_lit 131071)) ec47247_6126_1_1895) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2606 P ec47247_6126_1_1895 Bool.false (nat_lit 131071) (ec47247_6126_1_2991 P)

omit hL in
theorem ec47247_6126_1_3052 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_956 P) (ec47247_6126_1_893 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1344 ec47247_6126_1_1318) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2598 P (ec47247_6126_1_893 P) (ec47247_6126_1_956 P) ec47247_6126_1_1344 ec47247_6126_1_1318 (ec47247_6126_1_2596 P ec47247_6126_1_723 (ec47247_6126_1_893 P) (ec47247_6126_1_2471 P) (ec47247_6126_1_2815 P)) (ec47247_6126_1_2593 P ec47247_6126_1_683 (ec47247_6126_1_956 P) (ec47247_6126_1_2450 P) (ec47247_6126_1_2832 P))

omit hL in
theorem ec47247_6126_1_3054 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec47247_6126_1_739) (Nat.mul (nat_lit 2) ec47247_6126_1_1160) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2583 P ec47247_6126_1_739 ec47247_6126_1_1160 (nat_lit 2) (ec47247_6126_1_3022 P)

omit hL in
theorem ec47247_6126_1_3055 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_6126_1_739)) (Nat.mul (nat_lit 100) ec47247_6126_1_1143) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2579 P ec47247_6126_1_739 ec47247_6126_1_1143 (nat_lit 100) (ec47247_6126_1_3024 P)

omit hL in
theorem ec47247_6126_1_3056 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1344 ec47247_6126_1_1318) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3052 P (ec47247_6126_1_939 P)

omit hL in
theorem ec47247_6126_1_3058 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P) ec47247_6126_1_148 (ec47247_6126_1_1587 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2575 P ec47247_6126_1_148 (ec47247_6126_1_1035 P) (ec47247_6126_1_1587 P) (ec47247_6126_1_3023 P)

omit hL in
theorem ec47247_6126_1_3059 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1035 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_955 ec47247_6126_1_148) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2573 P ec47247_6126_1_148 (ec47247_6126_1_1035 P) (ec47247_6126_1_1587 P) (ec47247_6126_1_3023 P)

omit hL in
theorem ec47247_6126_1_3061 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) (ec47247_6126_1_1035 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_955 ec47247_6126_1_148) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2571 P ec47247_6126_1_148 (ec47247_6126_1_1035 P) (ec47247_6126_1_1587 P) (ec47247_6126_1_3023 P)

omit hL in
theorem ec47247_6126_1_3062 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_964 P) (ec47247_6126_1_118 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1365 ec47247_6126_1_1609) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2958 P (ec47247_6126_1_2571 P ec47247_6126_1_936 (ec47247_6126_1_964 P) (ec47247_6126_1_2543 P) (ec47247_6126_1_2572 P))

omit hL in
theorem ec47247_6126_1_3069 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1365 ec47247_6126_1_1609) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3062 P (ec47247_6126_1_1835 P)

omit hL in
theorem ec47247_6126_1_3070 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_177) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_862 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2596 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 93038931077541861295676981284)) (ec47247_6126_1_3030 P)

omit hL in
theorem ec47247_6126_1_3071 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)) ec47247_6126_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_862 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2593 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 93038931077541861295676981284)) (ec47247_6126_1_3030 P)

omit hL in
theorem ec47247_6126_1_3072 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (ec47247_6126_1_923 P) ec47247_6126_1_1719 → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_815 P) (ec47247_6126_1_923 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1336 ec47247_6126_1_1719) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2642 P (ec47247_6126_1_815 P) (ec47247_6126_1_923 P) ec47247_6126_1_1336 ec47247_6126_1_1719 (ec47247_6126_1_3026 P)

omit hL in
theorem ec47247_6126_1_3077 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_6126_1_1244 P))) (Nat.mul (nat_lit 65536) ec47247_6126_1_945) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2600 P (ec47247_6126_1_1244 P) ec47247_6126_1_945 (nat_lit 65536) (ec47247_6126_1_3031 P)

omit hL in
theorem ec47247_6126_1_3079 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) ec47247_6126_1_792 ec47247_6126_1_1127 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1783 P) ec47247_6126_1_792) (Nat.add ec47247_6126_1_1258 ec47247_6126_1_1127) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2646 P (ec47247_6126_1_1783 P) ec47247_6126_1_792 ec47247_6126_1_1258 ec47247_6126_1_1127 (ec47247_6126_1_3036 P)

omit hL in
theorem ec47247_6126_1_3080 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P) ec47247_6126_1_323 (ec47247_6126_1_1730 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2637 P ec47247_6126_1_323 (ec47247_6126_1_2087 P) (ec47247_6126_1_1730 P) (ec47247_6126_1_3037 P)

omit hL in
theorem ec47247_6126_1_3081 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_2087 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_962 ec47247_6126_1_323) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2638 P ec47247_6126_1_323 (ec47247_6126_1_2087 P) (ec47247_6126_1_1730 P) (ec47247_6126_1_3037 P)

omit hL in
theorem ec47247_6126_1_3082 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) (ec47247_6126_1_2087 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_962 ec47247_6126_1_323) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2639 P ec47247_6126_1_323 (ec47247_6126_1_2087 P) (ec47247_6126_1_1730 P) (ec47247_6126_1_3037 P)

omit hL in
theorem ec47247_6126_1_3092 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P) ec47247_6126_1_35 ec47247_6126_1_415 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2575 P ec47247_6126_1_35 (ec47247_6126_1_1244 P) ec47247_6126_1_415 (ec47247_6126_1_3058 P)

omit hL in
theorem ec47247_6126_1_3093 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1244 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_955 ec47247_6126_1_35) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2573 P ec47247_6126_1_35 (ec47247_6126_1_1244 P) ec47247_6126_1_415 (ec47247_6126_1_3058 P)

omit hL in
theorem ec47247_6126_1_3094 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) (ec47247_6126_1_1244 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_955 ec47247_6126_1_35) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2571 P ec47247_6126_1_35 (ec47247_6126_1_1244 P) ec47247_6126_1_415 (ec47247_6126_1_3058 P)

omit hL in
theorem ec47247_6126_1_3095 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) ec47247_6126_1_267 ec47247_6126_1_1079 → @LT.lt.{0} Real Real.instLT ec47247_6126_1_778 ec47247_6126_1_267 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1189 ec47247_6126_1_1079) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2578 P ec47247_6126_1_778 ec47247_6126_1_267 ec47247_6126_1_1189 ec47247_6126_1_1079 (ec47247_6126_1_3055 P)

omit hL in
theorem ec47247_6126_1_3096 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.mul (Nat.succ (nat_lit 131071)) ec47247_6126_1_1870) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2606 P ec47247_6126_1_1870 Bool.false (nat_lit 131071) (ec47247_6126_1_3056 P)

omit hL in
theorem ec47247_6126_1_3098 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (ec47247_6126_1_98 P) ec47247_6126_1_1598 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1035 P) (ec47247_6126_1_98 P)) (Nat.add ec47247_6126_1_1130 ec47247_6126_1_1598) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2581 P (ec47247_6126_1_1035 P) (ec47247_6126_1_98 P) ec47247_6126_1_1130 ec47247_6126_1_1598 (ec47247_6126_1_3061 P)

omit hL in
theorem ec47247_6126_1_3100 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (ec47247_6126_1_947 P) ec47247_6126_1_1261 → @Eq.{1} Real (ec47247_6126_1_1035 P) (ec47247_6126_1_947 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1118 ec47247_6126_1_1261) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2582 P (ec47247_6126_1_1035 P) (ec47247_6126_1_947 P) ec47247_6126_1_1118 ec47247_6126_1_1261 (ec47247_6126_1_3059 P)

omit hL in
theorem ec47247_6126_1_3101 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (Nat.add (Nat.add ec47247_6126_1_2537 ec47247_6126_1_2568) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec47247_6126_1_1408) ec47247_6126_1_1251)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)) (Nat.add ec47247_6126_1_2537 ec47247_6126_1_2568) s → @LE.le.{0} Real Real.instLE (ec47247_6126_1_2073 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec47247_6126_1_1768 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2878 P (ec47247_6126_1_2600 P (ec47247_6126_1_1768 P) ec47247_6126_1_1408 (nat_lit 2) (ec47247_6126_1_2596 P ec47247_6126_1_807 (ec47247_6126_1_1768 P) (ec47247_6126_1_2516 P) (ec47247_6126_1_2772 P)))

omit hL in
theorem ec47247_6126_1_3102 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (Nat.add (Nat.add ec47247_6126_1_2537 ec47247_6126_1_2568) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 2) ec47247_6126_1_1408) ec47247_6126_1_1251)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)) (Nat.add ec47247_6126_1_2537 ec47247_6126_1_2568) s → @LE.le.{0} Real Real.instLE (ec47247_6126_1_2073 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec47247_6126_1_1768 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3101 P (nat_lit 0)

omit hL in
theorem ec47247_6126_1_3103 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)) (Nat.add ec47247_6126_1_2537 ec47247_6126_1_2568) s → @LE.le.{0} Real Real.instLE (ec47247_6126_1_2073 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec47247_6126_1_1768 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3102 P (@Eq.refl.{1} Bool Bool.true)

omit hL in
theorem ec47247_6126_1_3104 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)) (Nat.add ec47247_6126_1_2537 ec47247_6126_1_2568) Bool.true → @LE.le.{0} Real Real.instLE (ec47247_6126_1_2073 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec47247_6126_1_1768 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3103 P Bool.true

omit hL in
theorem ec47247_6126_1_3110 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec47247_6126_1_177) (Nat.mul (nat_lit 1048576) ec47247_6126_1_932) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2601 P ec47247_6126_1_177 ec47247_6126_1_932 (nat_lit 1048576) (ec47247_6126_1_3071 P)

omit hL in
theorem ec47247_6126_1_3113 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.mul (Nat.succ (nat_lit 49)) ec47247_6126_1_1996) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2576 P ec47247_6126_1_1996 Bool.false (nat_lit 49) (ec47247_6126_1_3069 P)

omit hL in
theorem ec47247_6126_1_3120 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec47247_6126_1_101 ec47247_6126_1_416 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add ec47247_6126_1_1740 ec47247_6126_1_971) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2423 P ec47247_6126_1_416 ec47247_6126_1_101 ec47247_6126_1_1740 ec47247_6126_1_971 (ec47247_6126_1_2425 P ec47247_6126_1_160 ec47247_6126_1_91 ec47247_6126_1_1117 ec47247_6126_1_1121 (ec47247_6126_1_2414 P ec47247_6126_1_100 ec47247_6126_1_1051 (nat_lit 6) (ec47247_6126_1_2406 P ec47247_6126_1_357 ec47247_6126_1_100 (ec47247_6126_1_1619 P) (ec47247_6126_1_2804 P))) (ec47247_6126_1_2406 P ec47247_6126_1_440 ec47247_6126_1_91 (ec47247_6126_1_1762 P) (ec47247_6126_1_2794 P))) (ec47247_6126_1_2402 P ec47247_6126_1_112 ec47247_6126_1_101 (ec47247_6126_1_737 P) (ec47247_6126_1_2819 P))

omit hL in
theorem ec47247_6126_1_3123 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add ec47247_6126_1_1740 ec47247_6126_1_971) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3120 P ec47247_6126_1_514

omit hL in
theorem ec47247_6126_1_3130 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2478 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1244 P) ec47247_6126_1_800) (Nat.add ec47247_6126_1_852 ec47247_6126_1_1002) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2486 P (ec47247_6126_1_1244 P) ec47247_6126_1_800 ec47247_6126_1_852 ec47247_6126_1_1002 (ec47247_6126_1_2477 P (nat_lit 1) (ec47247_6126_1_1244 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206545800)) (ec47247_6126_1_2846 P)) (ec47247_6126_1_2482 P ec47247_6126_1_739 ec47247_6126_1_972 (nat_lit 2) (ec47247_6126_1_2477 P ec47247_6126_1_199 ec47247_6126_1_739 (ec47247_6126_1_1923 P) (ec47247_6126_1_2831 P)))

omit hL in
theorem ec47247_6126_1_3131 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (ec47247_6126_1_1398 P) ec47247_6126_1_1816 → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1308 P) (ec47247_6126_1_1398 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1021 ec47247_6126_1_1816) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2602 P (ec47247_6126_1_1308 P) (ec47247_6126_1_1398 P) ec47247_6126_1_1021 ec47247_6126_1_1816 (ec47247_6126_1_3077 P)

omit hL in
theorem ec47247_6126_1_3132 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1237 P) (ec47247_6126_1_1135 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_2020 ec47247_6126_1_1474) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2584 P (ec47247_6126_1_1135 P) (ec47247_6126_1_1237 P) ec47247_6126_1_2020 ec47247_6126_1_1474 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_6126_1_2574 P) (ec47247_6126_1_1038 P) (ec47247_6126_1_98 P) ec47247_6126_1_1530 ec47247_6126_1_1576 (ec47247_6126_1_2573 P ec47247_6126_1_833 (ec47247_6126_1_1038 P) (ec47247_6126_1_2509 P) (ec47247_6126_1_2790 P)) (ec47247_6126_1_2573 P ec47247_6126_1_883 (ec47247_6126_1_98 P) (ec47247_6126_1_2535 P) (ec47247_6126_1_2764 P))) (ec47247_6126_1_2571 P ec47247_6126_1_793 (ec47247_6126_1_1237 P) (ec47247_6126_1_2462 P) (ec47247_6126_1_2811 P))

omit hL in
theorem ec47247_6126_1_3134 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_962 ec47247_6126_1_246) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2638 P ec47247_6126_1_246 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_1646 P) (ec47247_6126_1_3080 P)

omit hL in
theorem ec47247_6126_1_3135 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_962 ec47247_6126_1_246) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2639 P ec47247_6126_1_246 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_1646 P) (ec47247_6126_1_3080 P)

omit hL in
theorem ec47247_6126_1_3136 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P) ec47247_6126_1_246 (ec47247_6126_1_1646 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2637 P ec47247_6126_1_246 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_1646 P) (ec47247_6126_1_3080 P)

omit hL in
theorem ec47247_6126_1_3138 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_177) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_955 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2573 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44272185776902923959400)) (ec47247_6126_1_3092 P)

omit hL in
theorem ec47247_6126_1_3139 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) ec47247_6126_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_955 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2571 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44272185776902923959400)) (ec47247_6126_1_3092 P)

omit hL in
theorem ec47247_6126_1_3140 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_2020 ec47247_6126_1_1474) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3132 P (ec47247_6126_1_2209 P)

omit hL in
theorem ec47247_6126_1_3142 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_830 P) (ec47247_6126_1_766 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1407 ec47247_6126_1_1440) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2582 P (ec47247_6126_1_830 P) (ec47247_6126_1_766 P) ec47247_6126_1_1407 ec47247_6126_1_1440 (ec47247_6126_1_2573 P ec47247_6126_1_722 (ec47247_6126_1_830 P) (ec47247_6126_1_2397 P) (ec47247_6126_1_2843 P)) (ec47247_6126_1_2571 P ec47247_6126_1_760 (ec47247_6126_1_766 P) (ec47247_6126_1_2443 P) (ec47247_6126_1_2830 P))

omit hL in
theorem ec47247_6126_1_3143 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1407 ec47247_6126_1_1440) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3142 P (ec47247_6126_1_810 P)

omit hL in
theorem ec47247_6126_1_3146 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.mul (Nat.succ (nat_lit 953599)) ec47247_6126_1_1970) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2416 P ec47247_6126_1_1970 Bool.false (nat_lit 953599) (ec47247_6126_1_3123 P)

omit hL in
theorem ec47247_6126_1_3149 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (ec47247_6126_1_1951 P) ec47247_6126_1_1790 → @LE.le.{0} Real Real.instLE (ec47247_6126_1_2087 P) (ec47247_6126_1_1951 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1201 ec47247_6126_1_1790) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2644 P (ec47247_6126_1_2087 P) (ec47247_6126_1_1951 P) ec47247_6126_1_1201 ec47247_6126_1_1790 (ec47247_6126_1_3081 P)

omit hL in
theorem ec47247_6126_1_3150 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (ec47247_6126_1_1141 P) ec47247_6126_1_1904 → @Eq.{1} Real (ec47247_6126_1_1244 P) (ec47247_6126_1_1141 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1060 ec47247_6126_1_1904) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2582 P (ec47247_6126_1_1244 P) (ec47247_6126_1_1141 P) ec47247_6126_1_1060 ec47247_6126_1_1904 (ec47247_6126_1_3093 P)

omit hL in
theorem ec47247_6126_1_3152 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add (nat_lit 0) ec47247_6126_1_932) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2602 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 (nat_lit 0) ec47247_6126_1_932 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_2595 P)) (ec47247_6126_1_3071 P)

omit hL in
theorem ec47247_6126_1_3153 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add (nat_lit 0) ec47247_6126_1_932) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3152 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hL in
theorem ec47247_6126_1_3167 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) ec47247_6126_1_2317 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1899 ec47247_6126_1_2317) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2607 P ec47247_6126_1_1899 ec47247_6126_1_2317 Bool.false Bool.false (ec47247_6126_1_3096 P)

omit hL in
theorem ec47247_6126_1_3169 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) ec47247_6126_1_1806 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_2009 ec47247_6126_1_1806) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2577 P ec47247_6126_1_2009 ec47247_6126_1_1806 Bool.false Bool.false (ec47247_6126_1_3113 P)

omit hL in
theorem ec47247_6126_1_3170 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_235 P) (ec47247_6126_1_126 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1586 ec47247_6126_1_1339) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2644 P (ec47247_6126_1_235 P) (ec47247_6126_1_126 P) ec47247_6126_1_1586 ec47247_6126_1_1339 (ec47247_6126_1_2638 P ec47247_6126_1_885 (ec47247_6126_1_235 P) (ec47247_6126_1_2554 P) (ec47247_6126_1_2775 P)) (ec47247_6126_1_2922 P)

omit hL in
theorem ec47247_6126_1_3171 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_2073 P) (ec47247_6126_1_2038 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1243 ec47247_6126_1_1956) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_6126_1_2595 P) (ec47247_6126_1_2073 P) (ec47247_6126_1_2038 P) ec47247_6126_1_1243 ec47247_6126_1_1956 (ec47247_6126_1_2596 P ec47247_6126_1_643 (ec47247_6126_1_2073 P) (ec47247_6126_1_2314 P) (ec47247_6126_1_2845 P)) (ec47247_6126_1_2605 P (ec47247_6126_1_1768 P) (ec47247_6126_1_1197 P) ec47247_6126_1_1411 ec47247_6126_1_1433 (ec47247_6126_1_2593 P ec47247_6126_1_807 (ec47247_6126_1_1768 P) (ec47247_6126_1_2516 P) (ec47247_6126_1_2772 P)) (ec47247_6126_1_2773 P))

omit hL in
theorem ec47247_6126_1_3177 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1243 ec47247_6126_1_1956) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3171 P (ec47247_6126_1_2037 P)

omit hL in
theorem ec47247_6126_1_3178 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 10000) ec47247_6126_1_1155) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2643 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1155 (nat_lit 10000) (ec47247_6126_1_3134 P)

omit hL in
theorem ec47247_6126_1_3179 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 360) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 360) ec47247_6126_1_1159) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2647 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1159 (nat_lit 360) (ec47247_6126_1_3135 P)

omit hL in
theorem ec47247_6126_1_3180 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec47247_6126_1_177) (Nat.mul (nat_lit 70) ec47247_6126_1_1023) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2583 P ec47247_6126_1_177 ec47247_6126_1_1023 (nat_lit 70) (ec47247_6126_1_3139 P)

omit hL in
theorem ec47247_6126_1_3181 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec47247_6126_1_177)) (Nat.mul (nat_lit 18446744073709551616) ec47247_6126_1_1030) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2579 P ec47247_6126_1_177 ec47247_6126_1_1030 (nat_lit 18446744073709551616) (ec47247_6126_1_3138 P)

omit hL in
theorem ec47247_6126_1_3184 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) ec47247_6126_1_2163 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add ec47247_6126_1_1994 ec47247_6126_1_2163) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2424 P ec47247_6126_1_1994 ec47247_6126_1_2163 Bool.false Bool.false (ec47247_6126_1_3146 P)

omit hL in
theorem ec47247_6126_1_3186 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_732 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_962 ec47247_6126_1_147) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2638 P ec47247_6126_1_147 (ec47247_6126_1_732 P) ec47247_6126_1_1106 (ec47247_6126_1_3136 P)

omit hL in
theorem ec47247_6126_1_3187 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) (ec47247_6126_1_732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_962 ec47247_6126_1_147) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2639 P ec47247_6126_1_147 (ec47247_6126_1_732 P) ec47247_6126_1_1106 (ec47247_6126_1_3136 P)

omit hL in
theorem ec47247_6126_1_3188 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P) ec47247_6126_1_147 ec47247_6126_1_1106 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2637 P ec47247_6126_1_147 (ec47247_6126_1_732 P) ec47247_6126_1_1106 (ec47247_6126_1_3136 P)

omit hL in
theorem ec47247_6126_1_3189 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_956 P) (ec47247_6126_1_98 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1392 ec47247_6126_1_1545) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2908 P (ec47247_6126_1_2639 P ec47247_6126_1_836 (ec47247_6126_1_98 P) (ec47247_6126_1_2547 P) (ec47247_6126_1_2800 P))

omit hL in
theorem ec47247_6126_1_3190 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1392 ec47247_6126_1_1545) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3189 P (ec47247_6126_1_1662 P)

omit hL in
theorem ec47247_6126_1_3191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.mul (Nat.succ (nat_lit 49)) ec47247_6126_1_1958) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2576 P ec47247_6126_1_1958 Bool.false (nat_lit 49) (ec47247_6126_1_3143 P)

omit hL in
theorem ec47247_6126_1_3192 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.mul (Nat.succ (nat_lit 49)) ec47247_6126_1_2196) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2576 P ec47247_6126_1_2196 Bool.false (nat_lit 49) (ec47247_6126_1_3140 P)

omit hL in
theorem ec47247_6126_1_3193 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add ec47247_6126_1_1876 ec47247_6126_1_1727) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2424 P ec47247_6126_1_1876 ec47247_6126_1_1727 Bool.false Bool.false (ec47247_6126_1_2416 P ec47247_6126_1_1851 Bool.false (nat_lit 3199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_6126_1_2410 P) (ec47247_6126_1_823 P) (ec47247_6126_1_386 P) ec47247_6126_1_1224 ec47247_6126_1_1386 (ec47247_6126_1_2406 P ec47247_6126_1_602 (ec47247_6126_1_823 P) (ec47247_6126_1_2115 P) (ec47247_6126_1_2780 P)) (ec47247_6126_1_2417 P (ec47247_6126_1_235 P) ec47247_6126_1_1326 (nat_lit 2) (ec47247_6126_1_2757 P)) (ec47247_6126_1_650 P))) (ec47247_6126_1_2416 P ec47247_6126_1_1706 Bool.false (nat_lit 953599) (ec47247_6126_1_2423 P ec47247_6126_1_101 ec47247_6126_1_869 ec47247_6126_1_975 ec47247_6126_1_1149 (ec47247_6126_1_2406 P ec47247_6126_1_112 ec47247_6126_1_101 (ec47247_6126_1_737 P) (ec47247_6126_1_2819 P)) (ec47247_6126_1_2402 P ec47247_6126_1_521 ec47247_6126_1_869 (ec47247_6126_1_1877 P) (ec47247_6126_1_2787 P)) ec47247_6126_1_1441))

omit hL in
theorem ec47247_6126_1_3195 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.mul (Nat.succ (nat_lit 23259732769385465321344729087)) ec47247_6126_1_952) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2606 P ec47247_6126_1_952 Bool.true (nat_lit 23259732769385465321344729087) (ec47247_6126_1_3153 P)

omit hL in
theorem ec47247_6126_1_3197 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add (nat_lit 0) ec47247_6126_1_1023) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2578 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 (nat_lit 0) ec47247_6126_1_1023 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_2574 P)) (ec47247_6126_1_3139 P)

omit hL in
theorem ec47247_6126_1_3198 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add (nat_lit 0) ec47247_6126_1_1023) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3197 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hL in
theorem ec47247_6126_1_3207 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.mul (Nat.succ (nat_lit 1)) ec47247_6126_1_2144) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2606 P ec47247_6126_1_2144 Bool.false (nat_lit 1) (ec47247_6126_1_3177 P)

omit hL in
theorem ec47247_6126_1_3208 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (ec47247_6126_1_732 P) ec47247_6126_1_1309 → @LT.lt.{0} Real Real.instLT ec47247_6126_1_271 (ec47247_6126_1_732 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1072 ec47247_6126_1_1309) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2578 P ec47247_6126_1_271 (ec47247_6126_1_732 P) ec47247_6126_1_1072 ec47247_6126_1_1309 (ec47247_6126_1_3181 P)

omit hL in
theorem ec47247_6126_1_3209 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_95 P))) ec47247_6126_1_1212 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec47247_6126_1_2636 P) (ec47247_6126_1_95 P) ec47247_6126_1_1212 (ec47247_6126_1_3179 P)

omit hL in
theorem ec47247_6126_1_3210 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P) ec47247_6126_1_51 ec47247_6126_1_428 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2637 P ec47247_6126_1_51 ec47247_6126_1_739 ec47247_6126_1_428 (ec47247_6126_1_3188 P)

omit hL in
theorem ec47247_6126_1_3211 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_739) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_962 ec47247_6126_1_51) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2638 P ec47247_6126_1_51 ec47247_6126_1_739 ec47247_6126_1_428 (ec47247_6126_1_3188 P)

omit hL in
theorem ec47247_6126_1_3212 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) ec47247_6126_1_739 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_962 ec47247_6126_1_51) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2639 P ec47247_6126_1_51 ec47247_6126_1_739 ec47247_6126_1_428 (ec47247_6126_1_3188 P)

omit hL in
theorem ec47247_6126_1_3214 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1159 → @LE.le.{0} Real Real.instLE (ec47247_6126_1_732 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1125 ec47247_6126_1_1159) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2644 P (ec47247_6126_1_732 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1125 ec47247_6126_1_1159 (ec47247_6126_1_3186 P)

omit hL in
theorem ec47247_6126_1_3215 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) ec47247_6126_1_268 ec47247_6126_1_1061 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_732 P) ec47247_6126_1_268) (Nat.add ec47247_6126_1_1107 ec47247_6126_1_1061) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2646 P (ec47247_6126_1_732 P) ec47247_6126_1_268 ec47247_6126_1_1107 ec47247_6126_1_1061 (ec47247_6126_1_3187 P)

omit hL in
theorem ec47247_6126_1_3216 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (ec47247_6126_1_893 P) ec47247_6126_1_1415 → @Eq.{1} Real (ec47247_6126_1_893 P) (ec47247_6126_1_94 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1209 ec47247_6126_1_1415) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2648 P (ec47247_6126_1_94 P) (ec47247_6126_1_893 P) ec47247_6126_1_1209 ec47247_6126_1_1415 (ec47247_6126_1_3178 P)

omit hL in
theorem ec47247_6126_1_3217 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_6126_1_1968) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2641 P ec47247_6126_1_1968 Bool.false (nat_lit 19660799) (ec47247_6126_1_3190 P)

omit hL in
theorem ec47247_6126_1_3224 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) ec47247_6126_1_2052 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1976 ec47247_6126_1_2052) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2577 P ec47247_6126_1_1976 ec47247_6126_1_2052 Bool.false Bool.false (ec47247_6126_1_3191 P)

omit hL in
theorem ec47247_6126_1_3226 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) ec47247_6126_1_2114 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_2206 ec47247_6126_1_2114) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2577 P ec47247_6126_1_2206 ec47247_6126_1_2114 Bool.false Bool.false (ec47247_6126_1_3192 P)

omit hL in
theorem ec47247_6126_1_3228 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) ec47247_6126_1_2172 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1032 ec47247_6126_1_2172) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2607 P ec47247_6126_1_1032 ec47247_6126_1_2172 Bool.true Bool.true (ec47247_6126_1_3195 P)

omit hL in
theorem ec47247_6126_1_3229 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.mul (Nat.succ (nat_lit 11068046444225730969529)) ec47247_6126_1_1077) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2576 P ec47247_6126_1_1077 Bool.true (nat_lit 11068046444225730969529) (ec47247_6126_1_3198 P)

omit hL in
theorem ec47247_6126_1_3230 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_893 P) (ec47247_6126_1_94 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1207 ec47247_6126_1_1345) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2948 P (ec47247_6126_1_2593 P ec47247_6126_1_723 (ec47247_6126_1_893 P) (ec47247_6126_1_2471 P) (ec47247_6126_1_2815 P))

omit hL in
theorem ec47247_6126_1_3232 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1207 ec47247_6126_1_1345) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3230 P (ec47247_6126_1_1606 P)

omit hL in
theorem ec47247_6126_1_3235 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) ec47247_6126_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_962 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2639 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13984853881228243318251780833280)) (ec47247_6126_1_3210 P)

omit hL in
theorem ec47247_6126_1_3236 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_177) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_962 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2638 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13984853881228243318251780833280)) (ec47247_6126_1_3210 P)

omit hL in
theorem ec47247_6126_1_3244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec47247_6126_1_739) (Nat.mul (nat_lit 2) ec47247_6126_1_1074) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2654 P (nat_lit 2) (ec47247_6126_1_3212 P)

omit hL in
theorem ec47247_6126_1_3245 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_6126_1_739)) (Nat.mul (nat_lit 100) ec47247_6126_1_1071) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2643 P ec47247_6126_1_739 ec47247_6126_1_1071 (nat_lit 100) (ec47247_6126_1_3211 P)

omit hL in
theorem ec47247_6126_1_3246 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec47247_6126_1_739) (Nat.mul (nat_lit 1) ec47247_6126_1_1074) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2654 P (nat_lit 1) (ec47247_6126_1_3212 P)

omit hL in
theorem ec47247_6126_1_3247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (ec47247_6126_1_964 P) ec47247_6126_1_1616 → @Eq.{1} Real (ec47247_6126_1_964 P) (ec47247_6126_1_118 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1212 ec47247_6126_1_1616) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2648 P (ec47247_6126_1_118 P) (ec47247_6126_1_964 P) ec47247_6126_1_1212 ec47247_6126_1_1616 (ec47247_6126_1_3209 P)

omit hL in
theorem ec47247_6126_1_3249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) ec47247_6126_1_1865 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_2154 ec47247_6126_1_1865) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2607 P ec47247_6126_1_2154 ec47247_6126_1_1865 Bool.false Bool.false (ec47247_6126_1_3207 P)

omit hL in
theorem ec47247_6126_1_3254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1197 P) ec47247_6126_1_268) (Nat.add ec47247_6126_1_1433 ec47247_6126_1_951) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2605 P (ec47247_6126_1_1197 P) ec47247_6126_1_268 ec47247_6126_1_1433 ec47247_6126_1_951 (ec47247_6126_1_2773 P) (ec47247_6126_1_3110 P)

omit hL in
theorem ec47247_6126_1_3260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1035 P) (ec47247_6126_1_98 P)) (Nat.add ec47247_6126_1_1130 ec47247_6126_1_1598) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3098 P (ec47247_6126_1_2571 P ec47247_6126_1_883 (ec47247_6126_1_98 P) (ec47247_6126_1_2535 P) (ec47247_6126_1_2764 P))

omit hL in
theorem ec47247_6126_1_3262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1035 P) (ec47247_6126_1_98 P))) (Nat.add ec47247_6126_1_1028 ec47247_6126_1_1395) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3038 P (ec47247_6126_1_2596 P ec47247_6126_1_749 (ec47247_6126_1_98 P) (ec47247_6126_1_2510 P) (ec47247_6126_1_2793 P))

omit hL in
theorem ec47247_6126_1_3270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1193 P) (ec47247_6126_1_2073 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1202 ec47247_6126_1_1251) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2602 P (ec47247_6126_1_1193 P) (ec47247_6126_1_2073 P) ec47247_6126_1_1202 ec47247_6126_1_1251 (ec47247_6126_1_2596 P ec47247_6126_1_546 (ec47247_6126_1_1193 P) (ec47247_6126_1_2227 P) (ec47247_6126_1_2852 P)) (ec47247_6126_1_2851 P)

omit hL in
theorem ec47247_6126_1_3271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) ec47247_6126_1_2198 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1132 ec47247_6126_1_2198) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2577 P ec47247_6126_1_1132 ec47247_6126_1_2198 Bool.true Bool.true (ec47247_6126_1_3229 P)

omit hL in
theorem ec47247_6126_1_3273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.mul (Nat.succ (nat_lit 131071)) ec47247_6126_1_1829) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2606 P ec47247_6126_1_1829 Bool.false (nat_lit 131071) (ec47247_6126_1_3232 P)

omit hL in
theorem ec47247_6126_1_3274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec47247_6126_1_177) (Nat.mul (nat_lit 70) ec47247_6126_1_1025) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2652 P (nat_lit 70) (ec47247_6126_1_3235 P)

omit hL in
theorem ec47247_6126_1_3275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec47247_6126_1_177)) (Nat.mul (nat_lit 18446744073709551616) ec47247_6126_1_1005) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2643 P ec47247_6126_1_177 ec47247_6126_1_1005 (nat_lit 18446744073709551616) (ec47247_6126_1_3236 P)

omit hL in
theorem ec47247_6126_1_3276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec47247_6126_1_177) (Nat.mul (nat_lit 1048576) ec47247_6126_1_1025) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2652 P (nat_lit 1048576) (ec47247_6126_1_3235 P)

omit hL in
theorem ec47247_6126_1_3282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) ec47247_6126_1_267 ec47247_6126_1_1075 → @LT.lt.{0} Real Real.instLT ec47247_6126_1_778 ec47247_6126_1_267 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1108 ec47247_6126_1_1075) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2642 P ec47247_6126_1_778 ec47247_6126_1_267 ec47247_6126_1_1108 ec47247_6126_1_1075 (ec47247_6126_1_3245 P)

omit hL in
theorem ec47247_6126_1_3285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add ec47247_6126_1_1711 ec47247_6126_1_1820) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2895 P (ec47247_6126_1_2416 P ec47247_6126_1_1801 Bool.false (nat_lit 953599) (ec47247_6126_1_2423 P ec47247_6126_1_187 ec47247_6126_1_91 ec47247_6126_1_1303 ec47247_6126_1_1129 (ec47247_6126_1_2414 P ec47247_6126_1_103 ec47247_6126_1_1241 (nat_lit 6) (ec47247_6126_1_2406 P ec47247_6126_1_685 ec47247_6126_1_103 (ec47247_6126_1_2212 P) (ec47247_6126_1_2770 P))) (ec47247_6126_1_2402 P ec47247_6126_1_440 ec47247_6126_1_91 (ec47247_6126_1_1762 P) (ec47247_6126_1_2794 P)) ec47247_6126_1_279))

omit hL in
theorem ec47247_6126_1_3291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (ec47247_6126_1_1244 P) ec47247_6126_1_944 → @Eq.{1} Real (ec47247_6126_1_1244 P) (ec47247_6126_1_1141 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1797 ec47247_6126_1_944) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2598 P (ec47247_6126_1_1141 P) (ec47247_6126_1_1244 P) ec47247_6126_1_1797 ec47247_6126_1_944 (ec47247_6126_1_3262 P)

omit hL in
theorem ec47247_6126_1_3292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add ec47247_6126_1_1037 ec47247_6126_1_1702) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2424 P ec47247_6126_1_1037 ec47247_6126_1_1702 Bool.true Bool.true (ec47247_6126_1_2416 P ec47247_6126_1_957 Bool.true (nat_lit 13114898) (ec47247_6126_1_2413 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 (nat_lit 0) ec47247_6126_1_934 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_2410 P)) (ec47247_6126_1_2402 P ec47247_6126_1_5 ec47247_6126_1_177 (ec47247_6126_1_401 P) (ec47247_6126_1_2825 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec47247_6126_1_2959 P)

omit hL in
theorem ec47247_6126_1_3293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add (nat_lit 0) ec47247_6126_1_1025) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2642 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 (nat_lit 0) ec47247_6126_1_1025 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_2636 P)) (ec47247_6126_1_3235 P)

omit hL in
theorem ec47247_6126_1_3294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add (nat_lit 0) ec47247_6126_1_1025) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3293 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hL in
theorem ec47247_6126_1_3299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (ec47247_6126_1_732 P) ec47247_6126_1_1107 → @LT.lt.{0} Real Real.instLT ec47247_6126_1_271 (ec47247_6126_1_732 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1059 ec47247_6126_1_1107) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2642 P ec47247_6126_1_271 (ec47247_6126_1_732 P) ec47247_6126_1_1059 ec47247_6126_1_1107 (ec47247_6126_1_3275 P)

omit hL in
theorem ec47247_6126_1_3308 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 44272185776902923959400) ec47247_6126_1_955 (Nat.add (Nat.add ec47247_6126_1_2563 ec47247_6126_1_2661) (Nat.mul (Nat.succ n) (Nat.add (ec47247_6126_1_991 ec47247_6126_1_760) (Nat.mul (nat_lit 8) ec47247_6126_1_1329))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) (Nat.add ec47247_6126_1_2563 ec47247_6126_1_2661) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec47247_6126_1_766 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2996 P (ec47247_6126_1_2573 P ec47247_6126_1_760 (ec47247_6126_1_766 P) (ec47247_6126_1_2443 P) (ec47247_6126_1_2830 P))

omit hL in
theorem ec47247_6126_1_3309 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 44272185776902923959400) ec47247_6126_1_955 (Nat.add (Nat.add ec47247_6126_1_2563 ec47247_6126_1_2661) (Nat.mul (Nat.succ (nat_lit 49)) (Nat.add (ec47247_6126_1_991 ec47247_6126_1_760) (Nat.mul (nat_lit 8) ec47247_6126_1_1329))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) (Nat.add ec47247_6126_1_2563 ec47247_6126_1_2661) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec47247_6126_1_766 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3308 P (nat_lit 49)

omit hL in
theorem ec47247_6126_1_3310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) (Nat.add ec47247_6126_1_2563 ec47247_6126_1_2661) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec47247_6126_1_766 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3309 P (@Eq.refl.{1} Bool Bool.true)

omit hL in
theorem ec47247_6126_1_3311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)) (Nat.add ec47247_6126_1_2563 ec47247_6126_1_2661) Bool.true → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec47247_6126_1_766 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3310 P Bool.true

omit hL in
theorem ec47247_6126_1_3317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_956 P) (ec47247_6126_1_893 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1405 ec47247_6126_1_1384) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2648 P (ec47247_6126_1_893 P) (ec47247_6126_1_956 P) ec47247_6126_1_1405 ec47247_6126_1_1384 (ec47247_6126_1_2638 P ec47247_6126_1_708 (ec47247_6126_1_893 P) (ec47247_6126_1_2465 P) (ec47247_6126_1_2849 P)) (ec47247_6126_1_2869 P)

omit hL in
theorem ec47247_6126_1_3318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.mul (Nat.succ (nat_lit 3496213470307060829176509104127)) ec47247_6126_1_1068) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2641 P ec47247_6126_1_1068 Bool.true (nat_lit 3496213470307060829176509104127) (ec47247_6126_1_3294 P)

omit hL in
theorem ec47247_6126_1_3319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_964 P) (ec47247_6126_1_118 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1212 ec47247_6126_1_1616) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3247 P (ec47247_6126_1_2639 P ec47247_6126_1_931 (ec47247_6126_1_964 P) (ec47247_6126_1_2565 P) (ec47247_6126_1_2640 P))

omit hL in
theorem ec47247_6126_1_3321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1405 ec47247_6126_1_1384) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3317 P (ec47247_6126_1_939 P)

omit hL in
theorem ec47247_6126_1_3324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1212 ec47247_6126_1_1616) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3319 P (ec47247_6126_1_1835 P)

omit hL in
theorem ec47247_6126_1_3344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_6126_1_1932) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2641 P ec47247_6126_1_1932 Bool.false (nat_lit 19660799) (ec47247_6126_1_3321 P)

omit hL in
theorem ec47247_6126_1_3345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_255 P) (ec47247_6126_1_830 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1211 ec47247_6126_1_1400) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3020 P (ec47247_6126_1_2571 P ec47247_6126_1_722 (ec47247_6126_1_830 P) (ec47247_6126_1_2397 P) (ec47247_6126_1_2843 P))

omit hL in
theorem ec47247_6126_1_3347 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) ec47247_6126_1_2162 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1134 ec47247_6126_1_2162) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2645 P ec47247_6126_1_1134 ec47247_6126_1_2162 Bool.true Bool.true (ec47247_6126_1_3318 P)

omit hL in
theorem ec47247_6126_1_3348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_6126_1_1940) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2641 P ec47247_6126_1_1940 Bool.false (nat_lit 19660799) (ec47247_6126_1_3324 P)

omit hL in
theorem ec47247_6126_1_3351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1211 ec47247_6126_1_1400) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3345 P (ec47247_6126_1_2191 P)

omit hL in
theorem ec47247_6126_1_3353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1237 P) (ec47247_6126_1_1135 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_2006 ec47247_6126_1_1434) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3032 P (ec47247_6126_1_2639 P ec47247_6126_1_759 (ec47247_6126_1_1237 P) (ec47247_6126_1_2503 P) (ec47247_6126_1_2835 P))

omit hL in
theorem ec47247_6126_1_3354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_732 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1297 ec47247_6126_1_1329) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2929 P (ec47247_6126_1_2863 P)

omit hL in
theorem ec47247_6126_1_3355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1297 ec47247_6126_1_1329) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3354 P (ec47247_6126_1_90 P)

omit hL in
theorem ec47247_6126_1_3360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_2006 ec47247_6126_1_1434) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3353 P (ec47247_6126_1_2209 P)

omit hL in
theorem ec47247_6126_1_3371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_732 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1122 ec47247_6126_1_1142) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2950 P (ec47247_6126_1_2868 P)

omit hL in
theorem ec47247_6126_1_3372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1122 ec47247_6126_1_1142) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3371 P (ec47247_6126_1_90 P)

omit hL in
theorem ec47247_6126_1_3373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.mul (Nat.succ (nat_lit 49)) ec47247_6126_1_1871) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2576 P ec47247_6126_1_1871 Bool.false (nat_lit 49) (ec47247_6126_1_3351 P)

omit hL in
theorem ec47247_6126_1_3374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.mul (Nat.succ (nat_lit 599)) ec47247_6126_1_1873) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2576 P ec47247_6126_1_1873 Bool.false (nat_lit 599) (ec47247_6126_1_3355 P)

omit hL in
theorem ec47247_6126_1_3376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) ec47247_6126_1_1993 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1963 ec47247_6126_1_1993) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2645 P ec47247_6126_1_1963 ec47247_6126_1_1993 Bool.false Bool.false (ec47247_6126_1_3348 P)

omit hL in
theorem ec47247_6126_1_3387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_6126_1_2176) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2641 P ec47247_6126_1_2176 Bool.false (nat_lit 19660799) (ec47247_6126_1_3360 P)

omit hL in
theorem ec47247_6126_1_3388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_235 P) ec47247_6126_1_800) (Nat.add ec47247_6126_1_1579 ec47247_6126_1_1119) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2646 P (ec47247_6126_1_235 P) ec47247_6126_1_800 ec47247_6126_1_1579 ec47247_6126_1_1119 (ec47247_6126_1_2639 P ec47247_6126_1_885 (ec47247_6126_1_235 P) (ec47247_6126_1_2554 P) (ec47247_6126_1_2775 P)) (ec47247_6126_1_3244 P)

omit hL in
theorem ec47247_6126_1_3396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.mul (Nat.succ (nat_lit 1260912639)) ec47247_6126_1_1755) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2606 P ec47247_6126_1_1755 Bool.false (nat_lit 1260912639) (ec47247_6126_1_3372 P)

omit hL in
theorem ec47247_6126_1_3399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_947 P) (ec47247_6126_1_134 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1262 ec47247_6126_1_1377) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2971 P (ec47247_6126_1_2880 P)

omit hL in
theorem ec47247_6126_1_3401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1262 ec47247_6126_1_1377) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3399 P (ec47247_6126_1_1837 P)

omit hL in
theorem ec47247_6126_1_3409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1237 P) (ec47247_6126_1_2087 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1443 ec47247_6126_1_1199) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2642 P (ec47247_6126_1_1237 P) (ec47247_6126_1_2087 P) ec47247_6126_1_1443 ec47247_6126_1_1199 (ec47247_6126_1_2638 P ec47247_6126_1_759 (ec47247_6126_1_1237 P) (ec47247_6126_1_2503 P) (ec47247_6126_1_2835 P)) (ec47247_6126_1_3082 P)

omit hL in
theorem ec47247_6126_1_3416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) ec47247_6126_1_1815 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1778 ec47247_6126_1_1815) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2607 P ec47247_6126_1_1778 ec47247_6126_1_1815 Bool.false Bool.true (ec47247_6126_1_3396 P)

omit hL in
theorem ec47247_6126_1_3417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1511 P) ec47247_6126_1_800) (Nat.add ec47247_6126_1_1378 ec47247_6126_1_1185) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2581 P (ec47247_6126_1_1511 P) ec47247_6126_1_800 ec47247_6126_1_1378 ec47247_6126_1_1185 (ec47247_6126_1_2571 P ec47247_6126_1_671 (ec47247_6126_1_1511 P) (ec47247_6126_1_2321 P) (ec47247_6126_1_2850 P)) (ec47247_6126_1_3054 P)

omit hL in
theorem ec47247_6126_1_3418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.mul (Nat.succ (nat_lit 49)) ec47247_6126_1_1872) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2576 P ec47247_6126_1_1872 Bool.false (nat_lit 49) (ec47247_6126_1_3401 P)

omit hL in
theorem ec47247_6126_1_3429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_947 P) (ec47247_6126_1_134 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1206 ec47247_6126_1_1058) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2981 P (ec47247_6126_1_2953 P)

omit hL in
theorem ec47247_6126_1_3434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1206 ec47247_6126_1_1058) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3429 P (ec47247_6126_1_1837 P)

omit hL in
theorem ec47247_6126_1_3442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) ec47247_6126_1_2390 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1898 ec47247_6126_1_2390) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2577 P ec47247_6126_1_1898 ec47247_6126_1_2390 Bool.false Bool.false (ec47247_6126_1_3418 P)

omit hL in
theorem ec47247_6126_1_3447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1783 P)) (ec47247_6126_1_984 ec47247_6126_1_490) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (Nat.add (Nat.add ec47247_6126_1_2552 ec47247_6126_1_2666) (Nat.mul (Nat.succ n) (Nat.add (ec47247_6126_1_984 ec47247_6126_1_490) (Nat.add ec47247_6126_1_1579 ec47247_6126_1_1119))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) (Nat.add ec47247_6126_1_2552 ec47247_6126_1_2666) Bool.true → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_963 P) (ec47247_6126_1_1783 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P) (Nat.add ec47247_6126_1_2552 ec47247_6126_1_2666) (ec47247_6126_1_963 P) (ec47247_6126_1_1783 P) (Nat.add ec47247_6126_1_1579 ec47247_6126_1_1119) (ec47247_6126_1_984 ec47247_6126_1_490) (ec47247_6126_1_3388 P)

omit hL in
theorem ec47247_6126_1_3453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add ec47247_6126_1_1796 ec47247_6126_1_2184) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2424 P ec47247_6126_1_1796 ec47247_6126_1_2184 Bool.false Bool.false (ec47247_6126_1_2416 P ec47247_6126_1_1772 Bool.false (nat_lit 3199) (ec47247_6126_1_2423 P (ec47247_6126_1_247 P) (ec47247_6126_1_770 P) ec47247_6126_1_904 ec47247_6126_1_1370 (ec47247_6126_1_2414 P (ec47247_6126_1_126 P) ec47247_6126_1_878 (nat_lit 300) (ec47247_6126_1_2406 P (nat_lit 1) (ec47247_6126_1_126 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 193422396)) (ec47247_6126_1_2827 P))) (ec47247_6126_1_2402 P ec47247_6126_1_782 (ec47247_6126_1_770 P) (ec47247_6126_1_2328 P) (ec47247_6126_1_2405 P)) (ec47247_6126_1_601 P))) (ec47247_6126_1_3193 P)

omit hL in
theorem ec47247_6126_1_3455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.mul (Nat.succ (nat_lit 131071)) ec47247_6126_1_1760) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2606 P ec47247_6126_1_1760 Bool.false (nat_lit 131071) (ec47247_6126_1_3434 P)

omit hL in
theorem ec47247_6126_1_3459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1035 P) (ec47247_6126_1_947 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1047 ec47247_6126_1_1013) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2990 P (ec47247_6126_1_2987 P)

omit hL in
theorem ec47247_6126_1_3460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1976 ec47247_6126_1_2052) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3224 P (ec47247_6126_1_2576 P ec47247_6126_1_2036 Bool.false (nat_lit 49) (ec47247_6126_1_2584 P (ec47247_6126_1_964 P) (ec47247_6126_1_1038 P) ec47247_6126_1_1615 ec47247_6126_1_1535 (ec47247_6126_1_2573 P ec47247_6126_1_936 (ec47247_6126_1_964 P) (ec47247_6126_1_2543 P) (ec47247_6126_1_2572 P)) (ec47247_6126_1_2571 P ec47247_6126_1_833 (ec47247_6126_1_1038 P) (ec47247_6126_1_2509 P) (ec47247_6126_1_2790 P)) (ec47247_6126_1_996 P)))

omit hL in
theorem ec47247_6126_1_3461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1047 ec47247_6126_1_1013) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3459 P (ec47247_6126_1_997 P)

omit hL in
theorem ec47247_6126_1_3462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_770 P) (ec47247_6126_1_247 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1372 ec47247_6126_1_1317) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3000 P (ec47247_6126_1_2977 P)

omit hL in
theorem ec47247_6126_1_3463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1372 ec47247_6126_1_1317) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3462 P (ec47247_6126_1_601 P)

omit hL in
theorem ec47247_6126_1_3469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_893 P) (ec47247_6126_1_94 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1209 ec47247_6126_1_1415) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3216 P (ec47247_6126_1_2639 P ec47247_6126_1_708 (ec47247_6126_1_893 P) (ec47247_6126_1_2465 P) (ec47247_6126_1_2849 P))

omit hL in
theorem ec47247_6126_1_3472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1209 ec47247_6126_1_1415) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3469 P (ec47247_6126_1_1606 P)

omit hL in
theorem ec47247_6126_1_3476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) ec47247_6126_1_1913 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1780 ec47247_6126_1_1913) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2607 P ec47247_6126_1_1780 ec47247_6126_1_1913 Bool.false Bool.false (ec47247_6126_1_3455 P)

omit hL in
theorem ec47247_6126_1_3480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.mul (Nat.succ (nat_lit 131071)) ec47247_6126_1_1691) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2606 P ec47247_6126_1_1691 Bool.false (nat_lit 131071) (ec47247_6126_1_3461 P)

omit hL in
theorem ec47247_6126_1_3482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec47247_6126_1_1887) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2641 P ec47247_6126_1_1887 Bool.false (nat_lit 65535) (ec47247_6126_1_3463 P)

omit hL in
theorem ec47247_6126_1_3483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1035 P) (ec47247_6126_1_947 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1118 ec47247_6126_1_1261) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3100 P (ec47247_6126_1_2932 P)

omit hL in
theorem ec47247_6126_1_3485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1118 ec47247_6126_1_1261) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3483 P (ec47247_6126_1_997 P)

omit hL in
theorem ec47247_6126_1_3493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) ec47247_6126_1_2253 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_2302 ec47247_6126_1_2253) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2577 P ec47247_6126_1_2302 ec47247_6126_1_2253 Bool.false Bool.false (ec47247_6126_1_3460 P)

omit hL in
theorem ec47247_6126_1_3497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_6126_1_1874) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2641 P ec47247_6126_1_1874 Bool.false (nat_lit 19660799) (ec47247_6126_1_3472 P)

omit hL in
theorem ec47247_6126_1_3501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.mul (Nat.succ (nat_lit 49)) ec47247_6126_1_1792) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2576 P ec47247_6126_1_1792 Bool.false (nat_lit 49) (ec47247_6126_1_3485 P)

omit hL in
theorem ec47247_6126_1_3502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) ec47247_6126_1_2219 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1712 ec47247_6126_1_2219) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2607 P ec47247_6126_1_1712 ec47247_6126_1_2219 Bool.false Bool.false (ec47247_6126_1_3480 P)

omit hL in
theorem ec47247_6126_1_3503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) ec47247_6126_1_1955 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1915 ec47247_6126_1_1955) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2645 P ec47247_6126_1_1915 ec47247_6126_1_1955 Bool.false Bool.false (ec47247_6126_1_3482 P)

omit hL in
theorem ec47247_6126_1_3508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_271 (ec47247_6126_1_732 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1072 ec47247_6126_1_1309) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3208 P (ec47247_6126_1_2892 P)

omit hL in
theorem ec47247_6126_1_3512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2574 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_255 P) (ec47247_6126_1_1244 P)) (Nat.add ec47247_6126_1_1220 ec47247_6126_1_1052) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3021 P (ec47247_6126_1_3094 P)

omit hL in
theorem ec47247_6126_1_3513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) ec47247_6126_1_2041 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1897 ec47247_6126_1_2041) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2645 P ec47247_6126_1_1897 ec47247_6126_1_2041 Bool.false Bool.false (ec47247_6126_1_3497 P)

omit hL in
theorem ec47247_6126_1_3537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add ec47247_6126_1_1807 ec47247_6126_1_1959) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2424 P ec47247_6126_1_1807 ec47247_6126_1_1959 Bool.false Bool.true (ec47247_6126_1_2416 P ec47247_6126_1_1786 Bool.false (nat_lit 22349) (ec47247_6126_1_2415 P ec47247_6126_1_780 ec47247_6126_1_174 ec47247_6126_1_1050 ec47247_6126_1_1316 (ec47247_6126_1_2448 P (nat_lit 594) (ec47247_6126_1_2818 P)) (ec47247_6126_1_2417 P ec47247_6126_1_103 ec47247_6126_1_1240 (nat_lit 256) (ec47247_6126_1_2402 P ec47247_6126_1_685 ec47247_6126_1_103 (ec47247_6126_1_2212 P) (ec47247_6126_1_2770 P))) ec47247_6126_1_517)) (ec47247_6126_1_3292 P)

omit hL in
theorem ec47247_6126_1_3548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) ec47247_6126_1_2327 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add ec47247_6126_1_2234 ec47247_6126_1_2327) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2424 P ec47247_6126_1_2234 ec47247_6126_1_2327 Bool.true Bool.false (ec47247_6126_1_3537 P)

omit hL in
theorem ec47247_6126_1_3555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_1237 P) (ec47247_6126_1_1782 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1483 ec47247_6126_1_1848) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2580 P (ec47247_6126_1_1237 P) (ec47247_6126_1_1782 P) ec47247_6126_1_1483 ec47247_6126_1_1848 (ec47247_6126_1_2573 P ec47247_6126_1_793 (ec47247_6126_1_1237 P) (ec47247_6126_1_2462 P) (ec47247_6126_1_2811 P)) (ec47247_6126_1_3417 P)

omit hL in
theorem ec47247_6126_1_3562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_778 ec47247_6126_1_267 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1189 ec47247_6126_1_1079) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3095 P (ec47247_6126_1_3180 P)

omit hL in
theorem ec47247_6126_1_3563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1189 ec47247_6126_1_1079) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3562 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit hL in
theorem ec47247_6126_1_3578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) ec47247_6126_1_1896 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1761 ec47247_6126_1_1896) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2577 P ec47247_6126_1_1761 ec47247_6126_1_1896 Bool.true Bool.false (ec47247_6126_1_3563 P)

omit hL in
theorem ec47247_6126_1_3582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1783 P) ec47247_6126_1_792) (Nat.add ec47247_6126_1_1258 ec47247_6126_1_1127) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3079 P (ec47247_6126_1_3246 P)

omit hL in
theorem ec47247_6126_1_3587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_732 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1125 ec47247_6126_1_1159) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3214 P (ec47247_6126_1_3135 P)

omit hL in
theorem ec47247_6126_1_3588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1125 ec47247_6126_1_1159) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3587 P (ec47247_6126_1_90 P)

omit hL in
theorem ec47247_6126_1_3595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1244 P) (ec47247_6126_1_1141 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1797 ec47247_6126_1_944) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3291 P (ec47247_6126_1_3029 P)

omit hL in
theorem ec47247_6126_1_3603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1308 P) (ec47247_6126_1_1398 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1021 ec47247_6126_1_1816) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3131 P (ec47247_6126_1_3254 P)

omit hL in
theorem ec47247_6126_1_3604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.mul (Nat.succ (nat_lit 189530111999)) ec47247_6126_1_1753) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2641 P ec47247_6126_1_1753 Bool.false (nat_lit 189530111999) (ec47247_6126_1_3588 P)

omit hL in
theorem ec47247_6126_1_3610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1244 P) (ec47247_6126_1_1141 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1060 ec47247_6126_1_1904) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3150 P (ec47247_6126_1_3260 P)

omit hL in
theorem ec47247_6126_1_3639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add ec47247_6126_1_1994 ec47247_6126_1_2163) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3184 P (ec47247_6126_1_3285 P)

omit hL in
theorem ec47247_6126_1_3649 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_732 P) ec47247_6126_1_268) (Nat.add ec47247_6126_1_1107 ec47247_6126_1_1061) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3215 P (ec47247_6126_1_3276 P)

omit hL in
theorem ec47247_6126_1_3650 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_271 (ec47247_6126_1_732 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1059 ec47247_6126_1_1107) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3299 P (ec47247_6126_1_3187 P)

omit hL in
theorem ec47247_6126_1_3653 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) ec47247_6126_1_2453 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add ec47247_6126_1_2339 ec47247_6126_1_2453) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2424 P ec47247_6126_1_2339 ec47247_6126_1_2453 Bool.false Bool.false (ec47247_6126_1_3639 P)

omit hL in
theorem ec47247_6126_1_3663 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_2154 ec47247_6126_1_1865) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3249 P (ec47247_6126_1_3273 P)

omit hL in
theorem ec47247_6126_1_3669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_778 ec47247_6126_1_267 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1108 ec47247_6126_1_1075) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3282 P (ec47247_6126_1_3274 P)

omit hL in
theorem ec47247_6126_1_3670 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1108 ec47247_6126_1_1075) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3669 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit hL in
theorem ec47247_6126_1_3677 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1511 P) (ec47247_6126_1_1421 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1374 ec47247_6126_1_1752) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2582 P (ec47247_6126_1_1511 P) (ec47247_6126_1_1421 P) ec47247_6126_1_1374 ec47247_6126_1_1752 (ec47247_6126_1_2573 P ec47247_6126_1_671 (ec47247_6126_1_1511 P) (ec47247_6126_1_2321 P) (ec47247_6126_1_2850 P)) (ec47247_6126_1_3512 P)

omit hL in
theorem ec47247_6126_1_3681 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.mul (Nat.succ (nat_lit 589823)) ec47247_6126_1_1723) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2641 P ec47247_6126_1_1723 Bool.true (nat_lit 589823) (ec47247_6126_1_3670 P)

omit hL in
theorem ec47247_6126_1_3683 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (Nat.add (Nat.add ec47247_6126_1_2552 ec47247_6126_1_2666) (Nat.mul (Nat.succ n) (Nat.add (ec47247_6126_1_984 ec47247_6126_1_490) (Nat.add ec47247_6126_1_1579 ec47247_6126_1_1119))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) (Nat.add ec47247_6126_1_2552 ec47247_6126_1_2666) Bool.true → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_963 P) (ec47247_6126_1_1783 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3447 P (ec47247_6126_1_3035 P)

omit hL in
theorem ec47247_6126_1_3684 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (Nat.add (Nat.add ec47247_6126_1_2552 ec47247_6126_1_2666) (Nat.mul (Nat.succ (nat_lit 19660799)) (Nat.add (ec47247_6126_1_984 ec47247_6126_1_490) (Nat.add ec47247_6126_1_1579 ec47247_6126_1_1119))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) (Nat.add ec47247_6126_1_2552 ec47247_6126_1_2666) Bool.true → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_963 P) (ec47247_6126_1_1783 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3683 P (nat_lit 19660799)

omit hL in
theorem ec47247_6126_1_3685 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)) (Nat.add ec47247_6126_1_2552 ec47247_6126_1_2666) Bool.true → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_963 P) (ec47247_6126_1_1783 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3684 P (@Eq.refl.{1} Bool Bool.true)

omit hL in
theorem ec47247_6126_1_3690 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1897 ec47247_6126_1_2041) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3513 P (ec47247_6126_1_2887 P)

omit hL in
theorem ec47247_6126_1_3698 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) ec47247_6126_1_1777 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1751 ec47247_6126_1_1777) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2645 P ec47247_6126_1_1751 ec47247_6126_1_1777 Bool.true Bool.false (ec47247_6126_1_3681 P)

omit hL in
theorem ec47247_6126_1_3701 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1963 ec47247_6126_1_1993) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3376 P (ec47247_6126_1_3217 P)

omit hL in
theorem ec47247_6126_1_3704 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1780 ec47247_6126_1_1913) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3476 P (ec47247_6126_1_3043 P)

omit hL in
theorem ec47247_6126_1_3716 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) ec47247_6126_1_2304 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_2283 ec47247_6126_1_2304) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2645 P ec47247_6126_1_2283 ec47247_6126_1_2304 Bool.false Bool.true (ec47247_6126_1_3701 P)

omit hL in
theorem ec47247_6126_1_3738 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_2009 ec47247_6126_1_1806) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3169 P (ec47247_6126_1_3501 P)

omit hL in
theorem ec47247_6126_1_3782 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_2087 P) (ec47247_6126_1_1951 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1201 ec47247_6126_1_1790) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3149 P (ec47247_6126_1_3582 P)

omit hL in
theorem ec47247_6126_1_3784 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1915 ec47247_6126_1_1955) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3503 P (ec47247_6126_1_3344 P)

omit hL in
theorem ec47247_6126_1_3790 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) ec47247_6126_1_2282 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_2258 ec47247_6126_1_2282) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2645 P ec47247_6126_1_2258 ec47247_6126_1_2282 Bool.false Bool.false (ec47247_6126_1_3784 P)

omit hL in
theorem ec47247_6126_1_3791 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_815 P) (ec47247_6126_1_923 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1336 ec47247_6126_1_1719) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3072 P (ec47247_6126_1_3649 P)

omit hL in
theorem ec47247_6126_1_3792 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1336 ec47247_6126_1_1719) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3791 P (ec47247_6126_1_1045 P)

omit hL in
theorem ec47247_6126_1_3796 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) ec47247_6126_1_1995 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_2045 ec47247_6126_1_1995) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2645 P ec47247_6126_1_2045 ec47247_6126_1_1995 Bool.true Bool.false (ec47247_6126_1_3792 P)

omit hL in
theorem ec47247_6126_1_3804 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1899 ec47247_6126_1_2317) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3167 P (ec47247_6126_1_3663 P)

omit hL in
theorem ec47247_6126_1_3811 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1761 ec47247_6126_1_1896) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3578 P (ec47247_6126_1_3374 P)

omit hL in
theorem ec47247_6126_1_3818 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add ec47247_6126_1_2234 ec47247_6126_1_2327) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3548 P (ec47247_6126_1_3453 P)

omit hL in
theorem ec47247_6126_1_3826 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) ec47247_6126_1_2569 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add ec47247_6126_1_2487 ec47247_6126_1_2569) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2424 P ec47247_6126_1_2487 ec47247_6126_1_2569 Bool.true Bool.false (ec47247_6126_1_3818 P)

omit hL in
theorem ec47247_6126_1_3859 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1712 ec47247_6126_1_2219) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3502 P (ec47247_6126_1_3704 P)

omit hL in
theorem ec47247_6126_1_3867 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) ec47247_6126_1_2461 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_2326 ec47247_6126_1_2461) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2607 P ec47247_6126_1_2326 ec47247_6126_1_2461 Bool.false Bool.true (ec47247_6126_1_3859 P)

omit hL in
theorem ec47247_6126_1_3875 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_2302 ec47247_6126_1_2253) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3493 P (ec47247_6126_1_3738 P)

omit hL in
theorem ec47247_6126_1_3883 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1751 ec47247_6126_1_1777) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3698 P (ec47247_6126_1_3604 P)

omit hL in
theorem ec47247_6126_1_3884 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1132 ec47247_6126_1_2198) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3271 P (ec47247_6126_1_3811 P)

omit hL in
theorem ec47247_6126_1_3885 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) ec47247_6126_1_2470 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_2272 ec47247_6126_1_2470) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2577 P ec47247_6126_1_2272 ec47247_6126_1_2470 Bool.true Bool.false (ec47247_6126_1_3884 P)

omit hL in
theorem ec47247_6126_1_3912 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_2258 ec47247_6126_1_2282) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3790 P (ec47247_6126_1_3690 P)

omit hL in
theorem ec47247_6126_1_3919 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1134 ec47247_6126_1_2162) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3347 P (ec47247_6126_1_3883 P)

omit hL in
theorem ec47247_6126_1_3920 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) ec47247_6126_1_2467 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_2249 ec47247_6126_1_2467) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2645 P ec47247_6126_1_2249 ec47247_6126_1_2467 Bool.true Bool.false (ec47247_6126_1_3919 P)

omit hL in
theorem ec47247_6126_1_3953 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_2272 ec47247_6126_1_2470) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3885 P (ec47247_6126_1_3875 P)

omit hL in
theorem ec47247_6126_1_3955 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) ec47247_6126_1_2661 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_2563 ec47247_6126_1_2661) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2577 P ec47247_6126_1_2563 ec47247_6126_1_2661 Bool.true Bool.true (ec47247_6126_1_3953 P)

omit hL in
theorem ec47247_6126_1_3971 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_2249 ec47247_6126_1_2467) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3920 P (ec47247_6126_1_3912 P)

omit hL in
theorem ec47247_6126_1_3972 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) ec47247_6126_1_2666 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_2552 ec47247_6126_1_2666) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2645 P ec47247_6126_1_2552 ec47247_6126_1_2666 Bool.true Bool.true (ec47247_6126_1_3971 P)

omit hL in
theorem ec47247_6126_1_4002 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (ec47247_6126_1_14 (ec47247_6126_1_2073 P) (ec47247_6126_1_1193 P)) → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1193 P) (ec47247_6126_1_2073 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (ec47247_6126_1_14 (ec47247_6126_1_2073 P) (ec47247_6126_1_1193 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec47247_6126_1_2073 P) (ec47247_6126_1_1193 P) h

omit hL in
theorem ec47247_6126_1_4003 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (ec47247_6126_1_14 (ec47247_6126_1_2073 P) (ec47247_6126_1_1193 P)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_1193 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_2073 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (ec47247_6126_1_14 (ec47247_6126_1_2073 P) (ec47247_6126_1_1193 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec47247_6126_1_1193 P) (ec47247_6126_1_2073 P) (ec47247_6126_1_4002 P h) (ec47247_6126_1_2108 P)

omit hL in
theorem ec47247_6126_1_4007 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (ec47247_6126_1_14 (ec47247_6126_1_2073 P) (ec47247_6126_1_1193 P)) → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1193 P) (ec47247_6126_1_2073 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (ec47247_6126_1_14 (ec47247_6126_1_2073 P) (ec47247_6126_1_1193 P))) ↦ ec47247_6126_1_4002 P h

end

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportSchedule
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds along the geometric sequence of box scales

At scale `u` the allowance `costBound` is `(u/H)^(1/10000)`. On the interval
from `span P 387` to `20 * H / K` it is small enough for Hermite
interpolation and large enough for congruence correction. Its increase
in a single expansion step covers the square of its current value.
This bounds the sum of all previous transport costs.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion Real

variable (P : ProbeParameters)

namespace Range

variable {P} {u : ℝ} (h : Range P u)
include h

omit h in
@[reducible] noncomputable def ec91734_3117_1_812 :
    Nat :=
  ec91734_3117_1_653 ec91734_3117_1_570

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


