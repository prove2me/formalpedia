-- Prove2me | Definitions.hex_5b.hex_07.Def_OAIQ844VE529
-- name    : OAIQ844VE529
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T05:17:18.411287+00:00
-- url     : https://prove2.me/theorems/5b070929-a350-5254-b047-bb2d65fc132d
-- title:
--   Definitions bundle OAIQ844VE529 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 588 declarations of OpenAI's Lean: 588 definitions. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_1`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_13`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_14`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_158`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_16`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_165`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_17`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_19`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_190`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_199`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_202`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_208`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_21`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_210`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_212`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_214`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_216`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_217`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_219`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_221`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_222`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_227`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_27`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_3`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_30`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_32`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_36`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_37`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_38`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_41`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_42`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_43`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_47`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_48`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_49`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_50`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_53` and 548 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CongruenceCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruenceCorrection.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE520` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE540`, `OAIQ844VE541`, `OAIQ844VE542` and `OAIQ844VE543`.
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

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruenceCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec47247_3649_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_3 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_13 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_14 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_8

omit hL in
@[reducible] noncomputable def ec47247_3649_1_17 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3649_1_4 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_19 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3649_1_3 P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec47247_3649_1_1

omit hL in
@[reducible] noncomputable def ec47247_3649_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_16

omit hL in
@[reducible] noncomputable def ec47247_3649_1_30 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3649_1_17 P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_27

omit hL in
@[reducible] noncomputable def ec47247_3649_1_36 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec47247_3649_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

omit hL in
@[reducible] noncomputable def ec47247_3649_1_37 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) (nat_lit 1) ec47247_3649_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2473859040950612))

omit hL in
@[reducible] noncomputable def ec47247_3649_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_32

omit hL in
@[reducible] noncomputable def ec47247_3649_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_38

omit hL in
@[reducible] noncomputable def ec47247_3649_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_41

omit hL in
@[reducible] noncomputable def ec47247_3649_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_42

omit hL in
@[reducible] noncomputable def ec47247_3649_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_43

omit hL in
@[reducible] noncomputable def ec47247_3649_1_48 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3649_1_40 (ec47247_3649_1_3 P) ec47247_3649_1_20

omit hL in
@[reducible] noncomputable def ec47247_3649_1_49 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) ec47247_3649_1_8 ec47247_3649_1_10 ec47247_3649_1_37

omit hL in
@[reducible] noncomputable def ec47247_3649_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_47

omit hL in
@[reducible] noncomputable def ec47247_3649_1_53 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3649_1_40 (ec47247_3649_1_17 P) ec47247_3649_1_18

omit hL in
@[reducible] noncomputable def ec47247_3649_1_55 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3649_1_48 P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_50

omit hL in
@[reducible] noncomputable def ec47247_3649_1_58 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3649_1_53 P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_57

omit hL in
@[reducible] noncomputable def ec47247_3649_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_60

omit hL in
@[reducible] noncomputable def ec47247_3649_1_64 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3649_1_29 ec47247_3649_1_46 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_62

omit hL in
@[reducible] noncomputable def ec47247_3649_1_67 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec47247_3649_1_64 P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_69 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3649_1_29 ec47247_3649_1_52 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_70 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) ec47247_3649_1_16 ec47247_3649_1_11 ec47247_3649_1_49

omit hL in
@[reducible] noncomputable def ec47247_3649_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_65

omit hL in
@[reducible] noncomputable def ec47247_3649_1_72 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3649_1_67 P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_74 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec47247_3649_1_69 P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_71

omit hL in
@[reducible] noncomputable def ec47247_3649_1_76 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3649_1_74 P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_75

omit hL in
@[reducible] noncomputable def ec47247_3649_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_77

omit hL in
@[reducible] noncomputable def ec47247_3649_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_79

omit hL in
@[reducible] noncomputable def ec47247_3649_1_81 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3649_1_29 (ec47247_3649_1_74 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_82 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec47247_3649_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec47247_3649_1_1 ec47247_3649_1_59 ec47247_3649_1_36

omit hL in
@[reducible] noncomputable def ec47247_3649_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_80

omit hL in
@[reducible] noncomputable def ec47247_3649_1_86 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3649_1_81 P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_97 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec47247_3649_1_21 ec47247_3649_1_82

omit hL in
@[reducible] noncomputable def ec47247_3649_1_123 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) ec47247_3649_1_27 ec47247_3649_1_51 ec47247_3649_1_70

omit hL in
@[reducible] noncomputable def ec47247_3649_1_140 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) ec47247_3649_1_32 ec47247_3649_1_12 ec47247_3649_1_123

omit hL in
@[reducible] noncomputable def ec47247_3649_1_158 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) ec47247_3649_1_38 (ec47247_3649_1_48 P) ec47247_3649_1_140

omit hL in
@[reducible] noncomputable def ec47247_3649_1_165 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_41) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) ec47247_3649_1_41 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_3649_1_158 P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_190 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) ec47247_3649_1_42 (ec47247_3649_1_55 P) (ec47247_3649_1_165 P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_193 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) ec47247_3649_1_43 (ec47247_3649_1_19 P) (ec47247_3649_1_190 P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_199 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) ec47247_3649_1_47 (ec47247_3649_1_72 P) (ec47247_3649_1_193 P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_202 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_50) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) ec47247_3649_1_50 (ec47247_3649_1_64 P) (ec47247_3649_1_199 P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_208 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_57) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) ec47247_3649_1_57 (ec47247_3649_1_86 P) (ec47247_3649_1_202 P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_210 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_60) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) ec47247_3649_1_60 (ec47247_3649_1_76 P) (ec47247_3649_1_208 P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_212 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_62) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) ec47247_3649_1_62 (ec47247_3649_1_14 P) (ec47247_3649_1_210 P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_214 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) ec47247_3649_1_65 (ec47247_3649_1_58 P) (ec47247_3649_1_212 P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_216 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_71) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) ec47247_3649_1_71 (ec47247_3649_1_30 P) (ec47247_3649_1_214 P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_217 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_75) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) ec47247_3649_1_75 (ec47247_3649_1_69 P) (ec47247_3649_1_216 P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_219 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_77) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) ec47247_3649_1_77 ec47247_3649_1_61 (ec47247_3649_1_217 P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_221 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_79) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) ec47247_3649_1_79 (ec47247_3649_1_0 L) (ec47247_3649_1_219 P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_222 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) ec47247_3649_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) ec47247_3649_1_80 ec47247_3649_1_15 (ec47247_3649_1_221 P L)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_227 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_16 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_18 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_20 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.ABC.Decoder.Root.step (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_34 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_41 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_42 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (L : Real) → Fintype.{0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.ABC.Transport.Box.instFintype (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L

omit hL in
@[reducible] noncomputable def ec47247_3900_1_46 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_47 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (L : Real) → OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.ABC.Transport.Box.val (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L

omit hL in
@[reducible] noncomputable def ec47247_3900_1_48 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec47247_3900_1_7

omit hL in
@[reducible] noncomputable def ec47247_3900_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_22

omit hL in
@[reducible] noncomputable def ec47247_3900_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec47247_3900_1_4

omit hL in
@[reducible] noncomputable def ec47247_3900_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec47247_3900_1_25

omit hL in
@[reducible] noncomputable def ec47247_3900_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec47247_3900_1_36

omit hL in
@[reducible] noncomputable def ec47247_3900_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec47247_3900_1_6

omit hL in
@[reducible] noncomputable def ec47247_3900_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec47247_3900_1_10

omit hL in
@[reducible] noncomputable def ec47247_3900_1_59 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec47247_3900_1_28 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec47247_3900_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec47247_3900_1_28

omit hL in
@[reducible] noncomputable def ec47247_3900_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec47247_3900_1_28

omit hL in
@[reducible] noncomputable def ec47247_3900_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec47247_3900_1_24

omit hL in
@[reducible] noncomputable def ec47247_3900_1_63 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_9 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_64 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_34 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec47247_3900_1_15

omit hL in
@[reducible] noncomputable def ec47247_3900_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec47247_3900_1_30

omit hL in
@[reducible] noncomputable def ec47247_3900_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec47247_3900_1_13

omit hL in
@[reducible] noncomputable def ec47247_3900_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_0

omit hL in
@[reducible] noncomputable def ec47247_3900_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_31

omit hL in
@[reducible] noncomputable def ec47247_3900_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec47247_3900_1_19

omit hL in
@[reducible] noncomputable def ec47247_3900_1_73 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec47247_3900_1_10 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec47247_3900_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec47247_3900_1_10

omit hL in
@[reducible] noncomputable def ec47247_3900_1_74 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_12 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_75 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_41 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_93 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → {β : Type} → {γ : outParam.{2} Type} → [self : HMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) β γ] → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → β → γ :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_96 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_74 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_70

omit hL in
@[reducible] noncomputable def ec47247_3900_1_98 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_63 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_99 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec47247_3900_1_64 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec47247_3900_1_57

omit hL in
@[reducible] noncomputable def ec47247_3900_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec47247_3900_1_65

omit hL in
@[reducible] noncomputable def ec47247_3900_1_103 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec47247_3900_1_64 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_53

omit hL in
@[reducible] noncomputable def ec47247_3900_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec47247_3900_1_60

omit hL in
@[reducible] noncomputable def ec47247_3900_1_108 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec47247_3900_1_60 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec47247_3900_1_60) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec47247_3900_1_60

omit hL in
@[reducible] noncomputable def ec47247_3900_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec47247_3900_1_55

omit hL in
@[reducible] noncomputable def ec47247_3900_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_69

omit hL in
@[reducible] noncomputable def ec47247_3900_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec47247_3900_1_56

omit hL in
@[reducible] noncomputable def ec47247_3900_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec47247_3900_1_68

omit hL in
@[reducible] noncomputable def ec47247_3900_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec47247_3900_1_58

omit hL in
@[reducible] noncomputable def ec47247_3900_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec47247_3900_1_61

omit hL in
@[reducible] noncomputable def ec47247_3900_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_97

omit hL in
@[reducible] noncomputable def ec47247_3900_1_155 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec47247_3900_1_96 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec47247_3900_1_100

omit hL in
@[reducible] noncomputable def ec47247_3900_1_166 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec47247_3900_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_3900_1_106

omit hL in
@[reducible] noncomputable def ec47247_3900_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec47247_3900_1_118

omit hL in
@[reducible] noncomputable def ec47247_3900_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec47247_3900_1_102

omit hL in
@[reducible] noncomputable def ec47247_3900_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_104

omit hL in
@[reducible] noncomputable def ec47247_3900_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_114

omit hL in
@[reducible] noncomputable def ec47247_3900_1_183 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1) (ec47247_3900_1_74 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

omit hL in
@[reducible] noncomputable def ec47247_3900_1_186 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (ec47247_3900_1_63 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

omit hL in
@[reducible] noncomputable def ec47247_3900_1_189 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_16 (ec47247_3900_1_63 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

omit hL in
@[reducible] noncomputable def ec47247_3900_1_192 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 87042658938466324318609735680))

omit hL in
@[reducible] noncomputable def ec47247_3900_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_177

omit hL in
@[reducible] noncomputable def ec47247_3900_1_199 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000))

omit hL in
@[reducible] noncomputable def ec47247_3900_1_204 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024))

omit hL in
@[reducible] noncomputable def ec47247_3900_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec47247_3900_1_168

omit hL in
@[reducible] noncomputable def ec47247_3900_1_209 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

omit hL in
@[reducible] noncomputable def ec47247_3900_1_210 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124))

omit hL in
@[reducible] noncomputable def ec47247_3900_1_211 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316655595033627904676))

omit hL in
@[reducible] noncomputable def ec47247_3900_1_212 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1690828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1690828) (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1690828))

omit hL in
@[reducible] noncomputable def ec47247_3900_1_213 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

omit hL in
@[reducible] noncomputable def ec47247_3900_1_214 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232))

omit hL in
@[reducible] noncomputable def ec47247_3900_1_216 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960))

omit hL in
@[reducible] noncomputable def ec47247_3900_1_217 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

omit hL in
@[reducible] noncomputable def ec47247_3900_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_153

omit hL in
@[reducible] noncomputable def ec47247_3900_1_224 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

omit hL in
@[reducible] noncomputable def ec47247_3900_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_181

omit hL in
@[reducible] noncomputable def ec47247_3900_1_237 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_96 P) ec47247_3900_1_49

omit hL in
@[reducible] noncomputable def ec47247_3900_1_243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_226

omit hL in
@[reducible] noncomputable def ec47247_3900_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_220

omit hL in
@[reducible] noncomputable def ec47247_3900_1_267 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_195

omit hL in
@[reducible] noncomputable def ec47247_3900_1_269 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) ec47247_3900_1_72

omit hL in
@[reducible] noncomputable def ec47247_3900_1_277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_267

omit hL in
@[reducible] noncomputable def ec47247_3900_1_283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_247

omit hL in
@[reducible] noncomputable def ec47247_3900_1_284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_243

omit hL in
@[reducible] noncomputable def ec47247_3900_1_296 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_277

omit hL in
@[reducible] noncomputable def ec47247_3900_1_297 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_283

omit hL in
@[reducible] noncomputable def ec47247_3900_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_284

omit hL in
@[reducible] noncomputable def ec47247_3900_1_299 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec47247_3900_1_4) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec47247_3900_1_4 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_3900_1_186 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_303 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_297

omit hL in
@[reducible] noncomputable def ec47247_3900_1_307 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_296

omit hL in
@[reducible] noncomputable def ec47247_3900_1_316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_298

omit hL in
@[reducible] noncomputable def ec47247_3900_1_319 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec47247_3900_1_28) :=
  ec47247_3900_1_59 ec47247_3900_1_45 ec47247_3900_1_210

omit hL in
@[reducible] noncomputable def ec47247_3900_1_320 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec47247_3900_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec47247_3900_1_15 ec47247_3900_1_45 ec47247_3900_1_199

omit hL in
@[reducible] noncomputable def ec47247_3900_1_322 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_236 (ec47247_3900_1_34 P) ec47247_3900_1_62

omit hL in
@[reducible] noncomputable def ec47247_3900_1_323 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec47247_3900_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec47247_3900_1_25 ec47247_3900_1_39 ec47247_3900_1_214

omit hL in
@[reducible] noncomputable def ec47247_3900_1_324 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec47247_3900_1_302

omit hL in
@[reducible] noncomputable def ec47247_3900_1_327 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_303

omit hL in
@[reducible] noncomputable def ec47247_3900_1_330 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec47247_3900_1_28) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_59 (ec47247_3900_1_64 P) ec47247_3900_1_210

omit hL in
@[reducible] noncomputable def ec47247_3900_1_331 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_307

omit hL in
@[reducible] noncomputable def ec47247_3900_1_332 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_316

omit hL in
@[reducible] noncomputable def ec47247_3900_1_333 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_322 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_334 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec47247_3900_1_324 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_342 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_331

omit hL in
@[reducible] noncomputable def ec47247_3900_1_343 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_332

omit hL in
@[reducible] noncomputable def ec47247_3900_1_346 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec47247_3900_1_28) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_59 (ec47247_3900_1_96 P) ec47247_3900_1_210

omit hL in
@[reducible] noncomputable def ec47247_3900_1_349 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → HMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing (ec47247_3900_1_269 P))

omit hL in
@[reducible] noncomputable def ec47247_3900_1_350 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_327

omit hL in
@[reducible] noncomputable def ec47247_3900_1_351 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec47247_3900_1_333 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_356 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec47247_3900_1_54 (ec47247_3900_1_299 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_358 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_350

omit hL in
@[reducible] noncomputable def ec47247_3900_1_360 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_343

omit hL in
@[reducible] noncomputable def ec47247_3900_1_362 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_342

omit hL in
@[reducible] noncomputable def ec47247_3900_1_369 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_358

omit hL in
@[reducible] noncomputable def ec47247_3900_1_374 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_362

omit hL in
@[reducible] noncomputable def ec47247_3900_1_376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_360

omit hL in
@[reducible] noncomputable def ec47247_3900_1_381 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_121 ec47247_3900_1_310 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_384 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec47247_3900_1_381 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_387 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_369

omit hL in
@[reducible] noncomputable def ec47247_3900_1_388 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_376

omit hL in
@[reducible] noncomputable def ec47247_3900_1_391 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_374

omit hL in
@[reducible] noncomputable def ec47247_3900_1_398 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec47247_3900_1_55) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec47247_3900_1_55 ec47247_3900_1_40 ec47247_3900_1_323

omit hL in
@[reducible] noncomputable def ec47247_3900_1_399 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_121 ec47247_3900_1_336 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_400 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_121 ec47247_3900_1_338 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_401 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_384 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_402 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_388

omit hL in
@[reducible] noncomputable def ec47247_3900_1_403 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_387

omit hL in
@[reducible] noncomputable def ec47247_3900_1_404 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_391

omit hL in
@[reducible] noncomputable def ec47247_3900_1_405 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec47247_3900_1_65) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec47247_3900_1_65 ec47247_3900_1_39 ec47247_3900_1_320

omit hL in
@[reducible] noncomputable def ec47247_3900_1_407 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_121 ec47247_3900_1_318 (ec47247_3900_1_74 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_409 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec47247_3900_1_400 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_410 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec47247_3900_1_399 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_416 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_407 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_418 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_404

omit hL in
@[reducible] noncomputable def ec47247_3900_1_420 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_402

omit hL in
@[reducible] noncomputable def ec47247_3900_1_422 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_178 (ec47247_3900_1_63 P) ec47247_3900_1_301

omit hL in
@[reducible] noncomputable def ec47247_3900_1_423 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_403

omit hL in
@[reducible] noncomputable def ec47247_3900_1_426 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_410 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_428 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_416 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_429 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_409 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_430 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec47247_3900_1_422 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_431 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec47247_3900_1_60 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec47247_3900_1_60) :=
  ec47247_3900_1_108 ec47247_3900_1_373

omit hL in
@[reducible] noncomputable def ec47247_3900_1_432 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_121 (ec47247_3900_1_63 P) ec47247_3900_1_337

omit hL in
@[reducible] noncomputable def ec47247_3900_1_434 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_11 (ec47247_3900_1_407 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_436 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_432 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_437 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_420

omit hL in
@[reducible] noncomputable def ec47247_3900_1_438 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec47247_3900_1_60) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_108 (ec47247_3900_1_96 P) (ec47247_3900_1_330 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_440 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_423

omit hL in
@[reducible] noncomputable def ec47247_3900_1_441 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_418

omit hL in
@[reducible] noncomputable def ec47247_3900_1_444 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_434 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_446 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_432 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_448 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec47247_3900_1_432 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_450 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_430 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_453 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec47247_3900_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec47247_3900_1_30 ec47247_3900_1_329 ec47247_3900_1_224

omit hL in
@[reducible] noncomputable def ec47247_3900_1_456 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec47247_3900_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec47247_3900_1_13 ec47247_3900_1_329 ec47247_3900_1_217

omit hL in
@[reducible] noncomputable def ec47247_3900_1_458 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_0 ec47247_3900_1_329 ec47247_3900_1_211

omit hL in
@[reducible] noncomputable def ec47247_3900_1_459 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_440

omit hL in
@[reducible] noncomputable def ec47247_3900_1_460 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_437

omit hL in
@[reducible] noncomputable def ec47247_3900_1_461 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec47247_3900_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec47247_3900_1_24 ec47247_3900_1_329 ec47247_3900_1_209

omit hL in
@[reducible] noncomputable def ec47247_3900_1_462 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec47247_3900_1_6) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) ec47247_3900_1_6 (ec47247_3900_1_333 P) ec47247_3900_1_216

omit hL in
@[reducible] noncomputable def ec47247_3900_1_463 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec47247_3900_1_36) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) ec47247_3900_1_36 (ec47247_3900_1_333 P) ec47247_3900_1_204

omit hL in
@[reducible] noncomputable def ec47247_3900_1_467 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_429 P) (ec47247_3900_1_48 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_469 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_459

omit hL in
@[reducible] noncomputable def ec47247_3900_1_470 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_460

omit hL in
@[reducible] noncomputable def ec47247_3900_1_474 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec47247_3900_1_109 ec47247_3900_1_398

omit hL in
@[reducible] noncomputable def ec47247_3900_1_477 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_21 L) (ec47247_3900_1_444 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_479 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_469

omit hL in
@[reducible] noncomputable def ec47247_3900_1_480 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_178 L (ec47247_3900_1_407 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_481 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_121 (ec47247_3900_1_410 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_482 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec47247_3900_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec47247_3900_1_19 ec47247_3900_1_363 ec47247_3900_1_213

omit hL in
@[reducible] noncomputable def ec47247_3900_1_485 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_470

omit hL in
@[reducible] noncomputable def ec47247_3900_1_487 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_121 (ec47247_3900_1_409 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_489 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_121 L (ec47247_3900_1_434 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_493 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_485

omit hL in
@[reducible] noncomputable def ec47247_3900_1_494 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_481 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_495 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_487 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_504 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_166 (ec47247_3900_1_438 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_505 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec47247_3900_1_102) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec47247_3900_1_102 ec47247_3900_1_44 ec47247_3900_1_405

omit hL in
@[reducible] noncomputable def ec47247_3900_1_506 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec47247_3900_1_66 ec47247_3900_1_453

omit hL in
@[reducible] noncomputable def ec47247_3900_1_507 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_489 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_508 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_9 (ec47247_3900_1_480 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_511 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec47247_3900_1_489 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_517 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_493

omit hL in
@[reducible] noncomputable def ec47247_3900_1_528 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec47247_3900_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec47247_3900_1_7 (ec47247_3900_1_407 P) (ec47247_3900_1_183 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_529 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_16 (ec47247_3900_1_481 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

omit hL in
@[reducible] noncomputable def ec47247_3900_1_530 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_69 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_3900_1_458

omit hL in
@[reducible] noncomputable def ec47247_3900_1_533 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_517

omit hL in
@[reducible] noncomputable def ec47247_3900_1_536 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec47247_3900_1_71 ec47247_3900_1_482

omit hL in
@[reducible] noncomputable def ec47247_3900_1_537 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec47247_3900_1_68) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec47247_3900_1_68 ec47247_3900_1_40 ec47247_3900_1_456

omit hL in
@[reducible] noncomputable def ec47247_3900_1_538 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec47247_3900_1_61) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec47247_3900_1_61 ec47247_3900_1_44 ec47247_3900_1_461

omit hL in
@[reducible] noncomputable def ec47247_3900_1_544 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_533

omit hL in
@[reducible] noncomputable def ec47247_3900_1_554 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec47247_3900_1_10) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_73 (ec47247_3900_1_432 P) (ec47247_3900_1_189 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_555 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec47247_3900_1_56) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) ec47247_3900_1_56 (ec47247_3900_1_64 P) (ec47247_3900_1_463 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_556 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_544

omit hL in
@[reducible] noncomputable def ec47247_3900_1_559 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec47247_3900_1_508 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_561 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_236 (ec47247_3900_1_430 P) ec47247_3900_1_67

omit hL in
@[reducible] noncomputable def ec47247_3900_1_564 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec47247_3900_1_51 (ec47247_3900_1_528 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_567 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_556

omit hL in
@[reducible] noncomputable def ec47247_3900_1_572 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_561 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_573 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec47247_3900_1_57) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) ec47247_3900_1_57 ec47247_3900_1_138 (ec47247_3900_1_462 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_577 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec47247_3900_1_60) :=
  ec47247_3900_1_431 ec47247_3900_1_319

omit hL in
@[reducible] noncomputable def ec47247_3900_1_578 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec47247_3900_1_171 ec47247_3900_1_505

omit hL in
@[reducible] noncomputable def ec47247_3900_1_584 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_567

omit hL in
@[reducible] noncomputable def ec47247_3900_1_594 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec47247_3900_1_58 (ec47247_3900_1_554 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_601 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec47247_3900_1_117 ec47247_3900_1_537

omit hL in
@[reducible] noncomputable def ec47247_3900_1_605 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec47247_3900_1_120 ec47247_3900_1_538

omit hL in
@[reducible] noncomputable def ec47247_3900_1_610 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_584

omit hL in
@[reducible] noncomputable def ec47247_3900_1_612 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec47247_3900_1_60) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_431 (ec47247_3900_1_346 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_629 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_610

omit hL in
@[reducible] noncomputable def ec47247_3900_1_634 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec47247_3900_1_115 (ec47247_3900_1_555 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_638 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_31) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) ec47247_3900_1_31 (ec47247_3900_1_507 P L) ec47247_3900_1_192

omit hL in
@[reducible] noncomputable def ec47247_3900_1_639 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1690828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_22) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1690828) ec47247_3900_1_22 (ec47247_3900_1_507 P L) ec47247_3900_1_212

omit hL in
@[reducible] noncomputable def ec47247_3900_1_642 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_629

omit hL in
@[reducible] noncomputable def ec47247_3900_1_647 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec47247_3900_1_166 ec47247_3900_1_577

omit hL in
@[reducible] noncomputable def ec47247_3900_1_655 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_642

omit hL in
@[reducible] noncomputable def ec47247_3900_1_662 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_655

omit hL in
@[reducible] noncomputable def ec47247_3900_1_670 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_166 (ec47247_3900_1_612 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_673 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_662

omit hL in
@[reducible] noncomputable def ec47247_3900_1_680 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_507 P L) ec47247_3900_1_345

omit hL in
@[reducible] noncomputable def ec47247_3900_1_685 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_178 (ec47247_3900_1_480 P L) ec47247_3900_1_305

omit hL in
@[reducible] noncomputable def ec47247_3900_1_687 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_673

omit hL in
@[reducible] noncomputable def ec47247_3900_1_690 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_121 (ec47247_3900_1_480 P L) ec47247_3900_1_335

omit hL in
@[reducible] noncomputable def ec47247_3900_1_698 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_9 (ec47247_3900_1_685 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_702 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ Real.exp (ec47247_3900_1_698 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_709 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1690828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_53) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1690828) ec47247_3900_1_53 ec47247_3900_1_138 (ec47247_3900_1_639 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_716 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_702 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_724 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_114 (ec47247_3900_1_333 P) (ec47247_3900_1_530 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_735 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec47247_3900_1_100) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) ec47247_3900_1_100 ec47247_3900_1_329 (ec47247_3900_1_573 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_742 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) ec47247_3900_1_70 ec47247_3900_1_329 (ec47247_3900_1_638 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_751 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_181) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_181 (ec47247_3900_1_64 P) (ec47247_3900_1_724 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_758 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec47247_3900_1_165 (ec47247_3900_1_735 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_764 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec47247_3900_1_10) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_73 (ec47247_3900_1_508 P L) (ec47247_3900_1_529 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_779 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_97) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) ec47247_3900_1_97 (ec47247_3900_1_21 L) (ec47247_3900_1_742 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_868 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_226) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_226 (ec47247_3900_1_401 P) (ec47247_3900_1_751 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_882 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_153) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) ec47247_3900_1_153 (ec47247_3900_1_399 P) (ec47247_3900_1_779 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_914 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_220) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) ec47247_3900_1_220 (ec47247_3900_1_322 P) (ec47247_3900_1_882 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_922 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_243) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_243 (ec47247_3900_1_381 P) (ec47247_3900_1_868 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_963 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_247) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) ec47247_3900_1_247 (ec47247_3900_1_444 P) (ec47247_3900_1_914 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_972 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_284) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_284 (ec47247_3900_1_495 P) (ec47247_3900_1_922 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_974 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_283) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) ec47247_3900_1_283 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_3900_1_963 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1004 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_298) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_298 (ec47247_3900_1_429 P) (ec47247_3900_1_972 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1006 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_297) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) ec47247_3900_1_297 (ec47247_3900_1_416 P) (ec47247_3900_1_974 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1014 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_316) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_316 (ec47247_3900_1_48 P) (ec47247_3900_1_1004 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1015 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_303) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) ec47247_3900_1_303 (ec47247_3900_1_96 P) (ec47247_3900_1_1006 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1019 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_327) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) ec47247_3900_1_327 ec47247_3900_1_49 (ec47247_3900_1_1015 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1028 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_350) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) ec47247_3900_1_350 ec47247_3900_1_44 (ec47247_3900_1_1019 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1034 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_332) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_332 (ec47247_3900_1_572 P) (ec47247_3900_1_1014 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1040 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_358) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) ec47247_3900_1_358 (ec47247_3900_1_333 P) (ec47247_3900_1_1028 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1044 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_343) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_343 (ec47247_3900_1_450 P) (ec47247_3900_1_1034 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1046 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_369) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) ec47247_3900_1_369 (ec47247_3900_1_64 P) (ec47247_3900_1_1040 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1048 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_387) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) ec47247_3900_1_387 (ec47247_3900_1_495 P) (ec47247_3900_1_1046 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1051 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_360) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_360 (ec47247_3900_1_716 P L) (ec47247_3900_1_1044 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1057 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_403) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) ec47247_3900_1_403 (ec47247_3900_1_429 P) (ec47247_3900_1_1048 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1059 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_423) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) ec47247_3900_1_423 (ec47247_3900_1_48 P) (ec47247_3900_1_1057 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1066 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_376) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_376 (ec47247_3900_1_698 P L) (ec47247_3900_1_1051 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1067 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_388) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_388 (ec47247_3900_1_400 P) (ec47247_3900_1_1066 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1069 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_440) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) ec47247_3900_1_440 (ec47247_3900_1_494 P) (ec47247_3900_1_1059 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1073 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_402) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_402 (ec47247_3900_1_432 P) (ec47247_3900_1_1067 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1074 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_459) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) ec47247_3900_1_459 (ec47247_3900_1_426 P) (ec47247_3900_1_1069 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1076 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 87042658938466324318609735680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 87042658938466324318609735680) ec47247_3900_1_469) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 87042658938466324318609735680) ec47247_3900_1_469 (ec47247_3900_1_400 P) (ec47247_3900_1_1074 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1077 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_420) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_420 (ec47247_3900_1_690 P L) (ec47247_3900_1_1073 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1078 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 87042658938466324318609735680) ec47247_3900_1_479 (ec47247_3900_1_1076 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1094 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_437) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_437 (ec47247_3900_1_63 P) (ec47247_3900_1_1077 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1098 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_460) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_460 (ec47247_3900_1_489 P L) (ec47247_3900_1_1094 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1100 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_470) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_470 (ec47247_3900_1_507 P L) (ec47247_3900_1_1098 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1102 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_485) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_485 (ec47247_3900_1_98 P) (ec47247_3900_1_1100 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1104 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_493) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_493 (ec47247_3900_1_46 P) (ec47247_3900_1_1102 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1107 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_517) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_517 (ec47247_3900_1_21 L) (ec47247_3900_1_1104 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1110 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_533) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_533 (ec47247_3900_1_444 P) (ec47247_3900_1_1107 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1115 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_544) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_544 ec47247_3900_1_44 (ec47247_3900_1_1110 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1117 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_556) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_556 (ec47247_3900_1_416 P) (ec47247_3900_1_1115 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1118 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_567) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_567 (ec47247_3900_1_96 P) (ec47247_3900_1_1117 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1120 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_584) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_584 ec47247_3900_1_49 (ec47247_3900_1_1118 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1122 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_610) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_610 ec47247_3900_1_373 (ec47247_3900_1_1120 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1123 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_629) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_629 (ec47247_3900_1_446 P) (ec47247_3900_1_1122 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1124 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_642) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_642 ec47247_3900_1_45 (ec47247_3900_1_1123 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1126 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_655) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_655 ec47247_3900_1_43 (ec47247_3900_1_1124 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1127 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_662) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_662 ec47247_3900_1_39 (ec47247_3900_1_1126 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1128 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) ec47247_3900_1_673) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) ec47247_3900_1_673 ec47247_3900_1_40 (ec47247_3900_1_1127 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1133 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1680 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1690828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_53) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_709 P L

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1681 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_489 P L

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1682 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_680 P L

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1683 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_511 P L

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1684 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_508 P L

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1685 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_507 P L

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1686 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec47247_3900_1_10) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_764 P L

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1687 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_20 P r

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1688 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1690828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_22) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_639 P L

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1689 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_12 (ec47247_3900_1_1687 P r)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1690 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.ABC.Decoder.Root.i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) r

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1691 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.ABC.Decoder.Root.j (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) r

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1692 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_121 (ec47247_3900_1_1689 P r) L

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1693 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_1689 P r)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1695 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_1692 P L r)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1696 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_559 P L (ec47247_3900_1_1692 P L r)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1698 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ Real.exp (ec47247_3900_1_1696 P L r)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1699 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec47247_3900_1_58) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec47247_3900_1_58 (ec47247_3900_1_1692 P L r) (ec47247_3900_1_1686 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1700 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1690828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1690828) ec47247_3900_1_104 (ec47247_3900_1_1695 P L r) (ec47247_3900_1_1680 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1701 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec47247_3900_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec47247_3900_1_118 (ec47247_3900_1_1681 P L) (ec47247_3900_1_1699 P L r)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1702 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1690828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_177) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1690828) ec47247_3900_1_177 (ec47247_3900_1_1693 P r) (ec47247_3900_1_1700 P L r)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1703 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1690828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_195) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1690828) ec47247_3900_1_195 ec47247_3900_1_329 (ec47247_3900_1_1702 P L r)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1705 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec47247_3900_1_168) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec47247_3900_1_168 (ec47247_3900_1_1696 P L r) (ec47247_3900_1_1701 P L r)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1706 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1690828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_267) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1690828) ec47247_3900_1_267 (ec47247_3900_1_21 L) (ec47247_3900_1_1703 P L r)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1710 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec47247_3900_1_206 (ec47247_3900_1_1705 P L r)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1715 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1690828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_277) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1690828) ec47247_3900_1_277 (ec47247_3900_1_444 P) (ec47247_3900_1_1706 P L r)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1716 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1690828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_296) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1690828) ec47247_3900_1_296 (ec47247_3900_1_416 P) (ec47247_3900_1_1715 P L r)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1717 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1690828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_307) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1690828) ec47247_3900_1_307 (ec47247_3900_1_96 P) (ec47247_3900_1_1716 P L r)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1718 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1690828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_331) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1690828) ec47247_3900_1_331 ec47247_3900_1_49 (ec47247_3900_1_1717 P L r)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1719 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1690828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_342) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1690828) ec47247_3900_1_342 ec47247_3900_1_44 (ec47247_3900_1_1718 P L r)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1720 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1690828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_362) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1690828) ec47247_3900_1_362 ec47247_3900_1_373 (ec47247_3900_1_1719 P L r)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1721 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1690828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_374) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1690828) ec47247_3900_1_374 ec47247_3900_1_190 (ec47247_3900_1_1720 P L r)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1722 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1690828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_391) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1690828) ec47247_3900_1_391 ec47247_3900_1_45 (ec47247_3900_1_1721 P L r)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1723 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1690828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_404) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1690828) ec47247_3900_1_404 ec47247_3900_1_39 (ec47247_3900_1_1722 P L r)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1724 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1690828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1690828) ec47247_3900_1_418) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1690828) ec47247_3900_1_418 ec47247_3900_1_40 (ec47247_3900_1_1723 P L r)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1727 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1690828) ec47247_3900_1_441 (ec47247_3900_1_1724 P L r)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1781 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1684 P L

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1782 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1681 P L

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1784 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec47247_3900_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1701 P L r

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1786 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1692 P L r

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1789 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_3900_1_1696 P L r

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1803 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_702 P L

omit hL in
@[reducible] noncomputable def ec47247_4351_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_2 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_11 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_12 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 360) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_6

omit hL in
@[reducible] noncomputable def ec47247_4351_1_16 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_4351_1_2 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_17 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_5 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec47247_4351_1_0

omit hL in
@[reducible] noncomputable def ec47247_4351_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_14

omit hL in
@[reducible] noncomputable def ec47247_4351_1_27 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_4351_1_17 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_24

omit hL in
@[reducible] noncomputable def ec47247_4351_1_33 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79699068508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79699068508) (nat_lit 1) ec47247_4351_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 79699068508))

omit hL in
@[reducible] noncomputable def ec47247_4351_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_29

omit hL in
@[reducible] noncomputable def ec47247_4351_1_35 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec47247_4351_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

omit hL in
@[reducible] noncomputable def ec47247_4351_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_34

omit hL in
@[reducible] noncomputable def ec47247_4351_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_37

omit hL in
@[reducible] noncomputable def ec47247_4351_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_38

omit hL in
@[reducible] noncomputable def ec47247_4351_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_39

omit hL in
@[reducible] noncomputable def ec47247_4351_1_44 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_4351_1_2 P) ec47247_4351_1_15

omit hL in
@[reducible] noncomputable def ec47247_4351_1_45 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79699068508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79699068508) ec47247_4351_1_6 ec47247_4351_1_9 ec47247_4351_1_33

omit hL in
@[reducible] noncomputable def ec47247_4351_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_40

omit hL in
@[reducible] noncomputable def ec47247_4351_1_49 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_4351_1_44 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_47

omit hL in
@[reducible] noncomputable def ec47247_4351_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_53

omit hL in
@[reducible] noncomputable def ec47247_4351_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_55

omit hL in
@[reducible] noncomputable def ec47247_4351_1_59 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_26 (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_57

omit hL in
@[reducible] noncomputable def ec47247_4351_1_61 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_26 ec47247_4351_1_51 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_60

omit hL in
@[reducible] noncomputable def ec47247_4351_1_63 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_26 ec47247_4351_1_50 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_65 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec47247_4351_1_63 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_66 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec47247_4351_1_61 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_62

omit hL in
@[reducible] noncomputable def ec47247_4351_1_69 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_4351_1_65 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_70 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_4351_1_66 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_68

omit hL in
@[reducible] noncomputable def ec47247_4351_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_71

omit hL in
@[reducible] noncomputable def ec47247_4351_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_74

omit hL in
@[reducible] noncomputable def ec47247_4351_1_78 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_26 (ec47247_4351_1_66 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_79 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec47247_4351_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec47247_4351_1_0 ec47247_4351_1_54 ec47247_4351_1_35

omit hL in
@[reducible] noncomputable def ec47247_4351_1_82 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_26 (ec47247_4351_1_65 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_83 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_4351_1_78 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_87 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_4351_1_82 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_99 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec47247_4351_1_18 ec47247_4351_1_79

omit hL in
@[reducible] noncomputable def ec47247_4351_1_100 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79699068508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79699068508) ec47247_4351_1_14 ec47247_4351_1_46 ec47247_4351_1_45

omit hL in
@[reducible] noncomputable def ec47247_4351_1_123 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79699068508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79699068508) ec47247_4351_1_24 ec47247_4351_1_8 ec47247_4351_1_100

omit hL in
@[reducible] noncomputable def ec47247_4351_1_139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79699068508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79699068508) ec47247_4351_1_29 ec47247_4351_1_10 ec47247_4351_1_123

omit hL in
@[reducible] noncomputable def ec47247_4351_1_153 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79699068508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_34) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79699068508) ec47247_4351_1_34 (ec47247_4351_1_44 P) ec47247_4351_1_139

omit hL in
@[reducible] noncomputable def ec47247_4351_1_159 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79699068508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_37) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79699068508) ec47247_4351_1_37 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_4351_1_153 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_173 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79699068508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79699068508) ec47247_4351_1_38 ec47247_4351_1_13 (ec47247_4351_1_159 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_178 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79699068508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_39) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79699068508) ec47247_4351_1_39 (ec47247_4351_1_49 P) (ec47247_4351_1_173 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_182 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79699068508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_40) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79699068508) ec47247_4351_1_40 (ec47247_4351_1_16 P) (ec47247_4351_1_178 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_188 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79699068508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79699068508) ec47247_4351_1_47 (ec47247_4351_1_83 P) (ec47247_4351_1_182 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_192 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79699068508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_53) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79699068508) ec47247_4351_1_53 (ec47247_4351_1_70 P) (ec47247_4351_1_188 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_193 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79699068508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_55) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79699068508) ec47247_4351_1_55 (ec47247_4351_1_11 P) (ec47247_4351_1_192 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_195 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79699068508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_57) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79699068508) ec47247_4351_1_57 (ec47247_4351_1_87 P) (ec47247_4351_1_193 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_198 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79699068508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_60) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79699068508) ec47247_4351_1_60 (ec47247_4351_1_69 P) (ec47247_4351_1_195 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_199 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79699068508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_62) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79699068508) ec47247_4351_1_62 (ec47247_4351_1_61 P) (ec47247_4351_1_198 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_201 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79699068508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_68) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79699068508) ec47247_4351_1_68 (ec47247_4351_1_63 P) (ec47247_4351_1_199 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_203 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79699068508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_71) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79699068508) ec47247_4351_1_71 ec47247_4351_1_56 (ec47247_4351_1_201 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_204 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79699068508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) ec47247_4351_1_74) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79699068508) ec47247_4351_1_74 (ec47247_4351_1_27 P) (ec47247_4351_1_203 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_207 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_0 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j

omit hL in
@[reducible] noncomputable def ec47247_4868_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_9 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → {β : Type} → {γ : outParam.{2} Type} → [self : HMul.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) β γ] → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → β → γ :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HMul.hMul.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_10 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → [Mul.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P)] → HMul.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @instHMul.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_16 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_18 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (L : Real) → OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.ABC.Transport.Box.val (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L

omit hL in
@[reducible] noncomputable def ec47247_4868_1_23 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (L : Real) → Fintype.{0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.ABC.Transport.Box.instFintype (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L

omit hL in
@[reducible] noncomputable def ec47247_4868_1_24 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.modulus P C j

omit hL in
@[reducible] noncomputable def ec47247_4868_1_25 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 360) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_27 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_31 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Int → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.ABC.Decoder.simple.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing

omit hL in
@[reducible] noncomputable def ec47247_4868_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_7

omit hL in
@[reducible] noncomputable def ec47247_4868_1_34 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_4868_1_16 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_35 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) → CommRing.{0} (ZMod (ec47247_4868_1_24 P C j)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ZMod.commRing (ec47247_4868_1_24 P C j)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_37 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4868_1_8 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_42 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @Nat.cast.{0} Int instNatCastInt (ec47247_4868_1_0 P j)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_45 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_47 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_4868_1_37 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_33

omit hL in
@[reducible] noncomputable def ec47247_4868_1_56 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @Dvd.dvd.{0} Int Int.instDvd (ec47247_4868_1_42 P j)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_49

omit hL in
@[reducible] noncomputable def ec47247_4868_1_61 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @Dvd.dvd.{0} Int (@semigroupDvd.{0} Int Int.instSemigroup) (ec47247_4868_1_42 P j)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_63 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec47247_4868_1_44 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

omit hL in
@[reducible] noncomputable def ec47247_4868_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_59

omit hL in
@[reducible] noncomputable def ec47247_4868_1_65 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517562171872202760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517562171872202760) (nat_lit 1) ec47247_4868_1_44 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2517562171872202760))

omit hL in
@[reducible] noncomputable def ec47247_4868_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_64

omit hL in
@[reducible] noncomputable def ec47247_4868_1_69 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4868_1_48 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) ec47247_4868_1_32

omit hL in
@[reducible] noncomputable def ec47247_4868_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_68

omit hL in
@[reducible] noncomputable def ec47247_4868_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_70

omit hL in
@[reducible] noncomputable def ec47247_4868_1_72 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Mul.{0} (@OAI.LinearAlgebra.Unitriangular.{0} (ec47247_4868_1_69 P) Int Int.instCommRing) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing (ec47247_4868_1_69 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_71

omit hL in
@[reducible] noncomputable def ec47247_4868_1_79 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Semigroup.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Monoid.toSemigroup.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (ec47247_4868_1_69 P))

omit hL in
@[reducible] noncomputable def ec47247_4868_1_80 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4868_1_67 (ec47247_4868_1_16 P) ec47247_4868_1_39

omit hL in
@[reducible] noncomputable def ec47247_4868_1_81 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec47247_4868_1_75

omit hL in
@[reducible] noncomputable def ec47247_4868_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_77

omit hL in
@[reducible] noncomputable def ec47247_4868_1_84 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_4868_1_80 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_85 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec47247_4868_1_81 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_83

omit hL in
@[reducible] noncomputable def ec47247_4868_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_88

omit hL in
@[reducible] noncomputable def ec47247_4868_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_91

omit hL in
@[reducible] noncomputable def ec47247_4868_1_95 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4868_1_51 ec47247_4868_1_78 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_96 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4868_1_51 ec47247_4868_1_76 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_98 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec47247_4868_1_96 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_99 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec47247_4868_1_95 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_92

omit hL in
@[reducible] noncomputable def ec47247_4868_1_102 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @ec47247_4868_1_9 P (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@ec47247_4868_1_10 P (ec47247_4868_1_72 P))

omit hL in
@[reducible] noncomputable def ec47247_4868_1_104 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_4868_1_99 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_105 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_4868_1_98 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_106 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4868_1_51 ec47247_4868_1_87 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_108 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec47247_4868_1_106 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_109 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @ec47247_4868_1_9 P (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@ec47247_4868_1_10 P (@Semigroup.toMul.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (ec47247_4868_1_79 P)))

omit hL in
@[reducible] noncomputable def ec47247_4868_1_111 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (ec47247_4868_1_15 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec47247_4868_1_36 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))

omit hL in
@[reducible] noncomputable def ec47247_4868_1_112 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_4868_1_108 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_116 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517562171872202760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517562171872202760) ec47247_4868_1_7 ec47247_4868_1_82 ec47247_4868_1_65

omit hL in
@[reducible] noncomputable def ec47247_4868_1_117 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → DecidableEq.{1} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.dec P C (ec47247_4868_1_111 P) A

omit hL in
@[reducible] noncomputable def ec47247_4868_1_118 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → Fintype.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.fin P C (ec47247_4868_1_111 P) A

omit hL in
@[reducible] noncomputable def ec47247_4868_1_119 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A → Int :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.node P C (ec47247_4868_1_111 P) A

omit hL in
@[reducible] noncomputable def ec47247_4868_1_120 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec47247_4868_1_72 P))

omit hL in
@[reducible] noncomputable def ec47247_4868_1_121 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → {α : Type} → [DecidableEq.{1} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A)] → [Zero.{0} α] → [One.{0} α] → One.{0} (Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) α) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ @Matrix.one.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_124 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec47247_4868_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec47247_4868_1_5 ec47247_4868_1_90 ec47247_4868_1_63

omit hL in
@[reducible] noncomputable def ec47247_4868_1_125 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4868_1_51 (ec47247_4868_1_108 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_126 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec47247_4868_1_125 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_129 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ @Prod.snd.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_130 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) → OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ @Prod.fst.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_131 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A → Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ @Prod.mk.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_132 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_4868_1_125 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_134 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_4868_1_126 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_136 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @Membership.mem.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (Set.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) (@Set.instMembership.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) (OAI.NumberTheory.ABC.Effective.Fold.alphabet (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec47247_4868_1_0 P j) (ec47247_4868_1_81 P))

omit hL in
@[reducible] noncomputable def ec47247_4868_1_142 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → (Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ @Function.comp.{1, 1, 1} (Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A)) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_143 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517562171872202760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517562171872202760) ec47247_4868_1_33 ec47247_4868_1_21 ec47247_4868_1_116

omit hL in
@[reducible] noncomputable def ec47247_4868_1_153 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4868_1_67 (ec47247_4868_1_111 P) ec47247_4868_1_36

omit hL in
@[reducible] noncomputable def ec47247_4868_1_191 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) → Type → Type :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_193 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517562171872202760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_49) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517562171872202760) ec47247_4868_1_49 (ec47247_4868_1_80 P) ec47247_4868_1_143

omit hL in
@[reducible] noncomputable def ec47247_4868_1_196 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → Real → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.IdentityTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (ec47247_4868_1_118 P C A) C j

omit hL in
@[reducible] noncomputable def ec47247_4868_1_197 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) Int → Real → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.BoundedTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (ec47247_4868_1_118 P C A) C j

omit hL in
@[reducible] noncomputable def ec47247_4868_1_198 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) → Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) Int → Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (ZMod (ec47247_4868_1_24 P C j)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.ABC.Transport.red (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (ec47247_4868_1_24 P C j)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_202 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) → ec47247_4868_1_191 P C A (ZMod (ec47247_4868_1_24 P C j)) → ec47247_4868_1_191 P C A (ZMod (ec47247_4868_1_24 P C j)) → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @Eq.{1} (ec47247_4868_1_191 P C A (ZMod (ec47247_4868_1_24 P C j)))

omit hL in
@[reducible] noncomputable def ec47247_4868_1_206 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → Fintype.{0} (Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ @instFintypeProd.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (ec47247_4868_1_23 P L) (ec47247_4868_1_118 P C A)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_214 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (b : Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A)) ↦ ec47247_4868_1_18 P L (ec47247_4868_1_130 P C L A b)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_215 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517562171872202760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517562171872202760) ec47247_4868_1_59 ec47247_4868_1_22 (ec47247_4868_1_193 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_220 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517562171872202760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_64) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517562171872202760) ec47247_4868_1_64 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_4868_1_215 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_229 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517562171872202760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_68) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517562171872202760) ec47247_4868_1_68 ec47247_4868_1_20 (ec47247_4868_1_220 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_237 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec47247_4868_1_153 P) (ec47247_4868_1_51 ec47247_4868_1_74 (ec47247_4868_1_153 P))

omit hL in
@[reducible] noncomputable def ec47247_4868_1_244 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517562171872202760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517562171872202760) ec47247_4868_1_70 ec47247_4868_1_29 (ec47247_4868_1_229 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_266 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517562171872202760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_71) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517562171872202760) ec47247_4868_1_71 (ec47247_4868_1_84 P) (ec47247_4868_1_244 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_267 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517562171872202760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_77) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517562171872202760) ec47247_4868_1_77 (ec47247_4868_1_34 P) (ec47247_4868_1_266 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_269 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → (Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → Real → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.IdentityTransport P (Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A)) (ec47247_4868_1_206 P C L A) C j (ec47247_4868_1_214 P C L A)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_270 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → (Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) → Real → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ @OAI.NumberTheory.ABC.Transport.Match (Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec47247_4868_1_206 P C L A) (ec47247_4868_1_214 P C L A)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_272 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → ec47247_4868_1_191 P C A Int :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ @OfNat.ofNat.{0} (ec47247_4868_1_191 P C A Int) (nat_lit 1) (@One.toOfNat1.{0} (ec47247_4868_1_191 P C A Int) (@ec47247_4868_1_121 P C A Int (ec47247_4868_1_117 P C A) (@MulZeroClass.toZero.{0} Int (@instMulZeroClassOfSemiring.{0} Int Int.instSemiring)) (@AddMonoidWithOne.toOne.{0} Int (@AddGroupWithOne.toAddMonoidWithOne.{0} Int (@Ring.toAddGroupWithOne.{0} Int Int.instRing)))))

omit hL in
@[reducible] noncomputable def ec47247_4868_1_275 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517562171872202760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_83) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517562171872202760) ec47247_4868_1_83 (ec47247_4868_1_105 P) (ec47247_4868_1_267 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_281 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517562171872202760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517562171872202760) ec47247_4868_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517562171872202760) ec47247_4868_1_88 (ec47247_4868_1_96 P) (ec47247_4868_1_275 P)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_282 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → ec47247_4868_1_191 P C A Int → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ @Eq.{1} (ec47247_4868_1_191 P C A Int) (ec47247_4868_1_272 P C A)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_283 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) → Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (ZMod (ec47247_4868_1_24 P C j)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec47247_4868_1_198 P C A j (ec47247_4868_1_272 P C A)

omit hL in
@[reducible] noncomputable def ec47247_4868_1_301 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (L : Real) → OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_4868_1_18 P L

omit hL in
@[reducible] noncomputable def ec47247_4868_1_302 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (L : Real) → Fintype.{0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_4868_1_23 P L

omit hL in
@[reducible] noncomputable def ec47247_4868_1_303 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (a : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ ec47247_4868_1_45 P a

omit hL in
@[reducible] noncomputable def ec47247_4868_1_304 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec47247_4868_1_56 P j

omit hL in
@[reducible] noncomputable def ec47247_4868_1_305 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec47247_4868_1_61 P j

omit hL in
@[reducible] noncomputable def ec47247_4868_1_306 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) → Type → Type :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ ec47247_4868_1_191 P C A

omit hL in
@[reducible] noncomputable def ec47247_4868_1_308 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec47247_4868_1_24 P C j

omit hL in
@[reducible] noncomputable def ec47247_4868_1_309 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → DecidableEq.{1} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ ec47247_4868_1_117 P C A

omit hL in
@[reducible] noncomputable def ec47247_4868_1_310 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → ec47247_4868_1_191 P C A Int → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ ec47247_4868_1_282 P C A

omit hL in
@[reducible] noncomputable def ec47247_4868_1_311 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → Fintype.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ ec47247_4868_1_118 P C A

omit hL in
@[reducible] noncomputable def ec47247_4868_1_312 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) → CommRing.{0} (ZMod (ec47247_4868_1_24 P C j)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec47247_4868_1_35 P C j

omit hL in
@[reducible] noncomputable def ec47247_4868_1_313 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → ec47247_4868_1_191 P C A Int :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ ec47247_4868_1_272 P C A

omit hL in
@[reducible] noncomputable def ec47247_4868_1_314 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A → Int :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ ec47247_4868_1_119 P C A

omit hL in
@[reducible] noncomputable def ec47247_4868_1_315 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → (Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ ec47247_4868_1_142 P C L A

omit hL in
@[reducible] noncomputable def ec47247_4868_1_316 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) Int → Real → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec47247_4868_1_197 P C A j

omit hL in
@[reducible] noncomputable def ec47247_4868_1_317 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) → Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) Int → Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (ZMod (ec47247_4868_1_24 P C j)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec47247_4868_1_198 P C A j

omit hL in
@[reducible] noncomputable def ec47247_4868_1_319 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) → OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ ec47247_4868_1_130 P C L A

omit hL in
@[reducible] noncomputable def ec47247_4868_1_320 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → (Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) → Real → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ ec47247_4868_1_270 P C L A

omit hL in
@[reducible] noncomputable def ec47247_4868_1_321 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) → Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (ZMod (ec47247_4868_1_24 P C j)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec47247_4868_1_283 P C A j

omit hL in
@[reducible] noncomputable def ec47247_4868_1_322 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ ec47247_4868_1_129 P C L A

omit hL in
@[reducible] noncomputable def ec47247_4868_1_323 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A → Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ ec47247_4868_1_131 P C L A

omit hL in
@[reducible] noncomputable def ec47247_4868_1_324 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → Real → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec47247_4868_1_196 P C A j

omit hL in
@[reducible] noncomputable def ec47247_4868_1_325 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) → ec47247_4868_1_191 P C A (ZMod (ec47247_4868_1_24 P C j)) → ec47247_4868_1_191 P C A (ZMod (ec47247_4868_1_24 P C j)) → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec47247_4868_1_202 P C A j

omit hL in
@[reducible] noncomputable def ec47247_4868_1_326 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → (Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → Real → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec47247_4868_1_269 P C L A j

omit hL in
@[reducible] noncomputable def ec47247_4868_1_327 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (a : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (b : Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A)) ↦ ec47247_4868_1_120 P (ec47247_4868_1_301 P L (ec47247_4868_1_319 P C L A b)) a

omit hL in
@[reducible] noncomputable def ec47247_4868_1_328 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (L : Real) → OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_4868_1_301 P L

omit hL in
@[reducible] noncomputable def ec47247_4868_1_329 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec47247_4868_1_304 P j

omit hL in
@[reducible] noncomputable def ec47247_4868_1_330 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (L : Real) → Fintype.{0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_4868_1_302 P L

omit hL in
@[reducible] noncomputable def ec47247_4868_1_331 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec47247_4868_1_305 P j

omit hL in
@[reducible] noncomputable def ec47247_4868_1_332 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) → Int → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ ec47247_4868_1_31 P i

omit hL in
@[reducible] noncomputable def ec47247_4868_1_333 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (a : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ ec47247_4868_1_303 P a

omit hL in
@[reducible] noncomputable def ec47247_4868_1_334 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A → Int :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ ec47247_4868_1_314 P C A

omit hL in
@[reducible] noncomputable def ec47247_4868_1_335 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → ec47247_4868_1_191 P C A Int → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ ec47247_4868_1_310 P C A

end

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


