-- Prove2me | Definitions.hex_b4.hex_c8.Def_OAIQ844VE563
-- name    : OAIQ844VE563
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T06:15:38.891751+00:00
-- url     : https://prove2.me/theorems/b4c86a0c-c651-53e8-a9bb-53c48f7be26a
-- title:
--   Definitions bundle OAIQ844VE563 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 841 declarations of OpenAI's Lean: 840 definitions and 1 inductive type or structure. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CentralTransport`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1016`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1017`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1019`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1020`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1062`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1063`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1069`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1145`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1192`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_231`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2478`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2492`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2493`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2498`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_250`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2503`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2504`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2505`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2506`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2509`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2510`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2514`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2515`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2516`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2520`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2530`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2531`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2533`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2534`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2535`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2536`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2538`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2543`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2544`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2546`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2547`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2550` and 801 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CongruenceCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruenceCorrection.lean), [`EffectiveVojta_Obstruction_TranslationPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TranslationPath.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE555` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE568`, `OAIQ844VE569`, `OAIQ844VE570`, `OAIQ844VE571`, `OAIQ844VE572`, `OAIQ844VE573`, `OAIQ844VE574` and `OAIQ844VE575`.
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
import Definitions.hex_a2.hex_dd.Def_OAIQ844VE555

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruenceCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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
@[reducible] noncomputable def ec47247_6126_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec47247_6126_1_17

omit hL in
@[reducible] noncomputable def ec47247_6126_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec47247_6126_1_120

omit hL in
@[reducible] noncomputable def ec47247_6126_1_250 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec47247_6126_1_136

omit hL in
@[reducible] noncomputable def ec47247_6126_1_305 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec47247_6126_1_250

omit hL in
@[reducible] noncomputable def ec47247_6126_1_315 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec47247_6126_1_231

omit hL in
@[reducible] noncomputable def ec47247_6126_1_362 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec47247_6126_1_241

omit hL in
@[reducible] noncomputable def ec47247_6126_1_435 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec47247_6126_1_362

omit hL in
@[reducible] noncomputable def ec47247_6126_1_485 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec47247_6126_1_315

omit hL in
@[reducible] noncomputable def ec47247_6126_1_541 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec47247_6126_1_485

omit hL in
@[reducible] noncomputable def ec47247_6126_1_622 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec47247_6126_1_541

omit hL in
@[reducible] noncomputable def ec47247_6126_1_625 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1652828269004375827054000) ec47247_6126_1_548

omit hL in
@[reducible] noncomputable def ec47247_6126_1_672 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1652828269004375827054000) ec47247_6126_1_625

omit hL in
@[reducible] noncomputable def ec47247_6126_1_708 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13984853881228243318251780833280) ec47247_6126_1_651

omit hL in
@[reducible] noncomputable def ec47247_6126_1_716 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_653

omit hL in
@[reducible] noncomputable def ec47247_6126_1_723 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 93038931077541861295676981284) ec47247_6126_1_683

omit hL in
@[reducible] noncomputable def ec47247_6126_1_725 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1652828269004375827054000) ec47247_6126_1_672

omit hL in
@[reducible] noncomputable def ec47247_6126_1_742 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46519465538770930647838490744) ec47247_6126_1_719

omit hL in
@[reducible] noncomputable def ec47247_6126_1_745 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1652828269004375827054000) ec47247_6126_1_725

omit hL in
@[reducible] noncomputable def ec47247_6126_1_749 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 93038931077541861295676981284) ec47247_6126_1_723

omit hL in
@[reducible] noncomputable def ec47247_6126_1_755 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_716

omit hL in
@[reducible] noncomputable def ec47247_6126_1_759 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13984853881228243318251780833280) ec47247_6126_1_708

omit hL in
@[reducible] noncomputable def ec47247_6126_1_774 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1652828269004375827054000) ec47247_6126_1_745

omit hL in
@[reducible] noncomputable def ec47247_6126_1_781 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_755

omit hL in
@[reducible] noncomputable def ec47247_6126_1_788 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206545800) ec47247_6126_1_740

omit hL in
@[reducible] noncomputable def ec47247_6126_1_789 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46519465538770930647838490744) ec47247_6126_1_742

omit hL in
@[reducible] noncomputable def ec47247_6126_1_793 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44272185776902923959400) ec47247_6126_1_760

omit hL in
@[reducible] noncomputable def ec47247_6126_1_794 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13984853881228243318251780833280) ec47247_6126_1_759

omit hL in
@[reducible] noncomputable def ec47247_6126_1_807 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 93038931077541861295676981284) ec47247_6126_1_749

omit hL in
@[reducible] noncomputable def ec47247_6126_1_833 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44272185776902923959400) ec47247_6126_1_793

omit hL in
@[reducible] noncomputable def ec47247_6126_1_836 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13984853881228243318251780833280) ec47247_6126_1_794

omit hL in
@[reducible] noncomputable def ec47247_6126_1_837 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46519465538770930647838490744) ec47247_6126_1_789

omit hL in
@[reducible] noncomputable def ec47247_6126_1_844 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1652828269004375827054000) ec47247_6126_1_774

omit hL in
@[reducible] noncomputable def ec47247_6126_1_847 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_781

omit hL in
@[reducible] noncomputable def ec47247_6126_1_850 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13955839661557492218057338388480) ec47247_6126_1_777

omit hL in
@[reducible] noncomputable def ec47247_6126_1_854 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 93038931077541861295676981284) ec47247_6126_1_807

omit hL in
@[reducible] noncomputable def ec47247_6126_1_862 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 93038931077541861295676981284) ec47247_6126_1_854

omit hL in
@[reducible] noncomputable def ec47247_6126_1_867 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1652828269004375827054000) ec47247_6126_1_844

omit hL in
@[reducible] noncomputable def ec47247_6126_1_868 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46519465538770930647838490744) ec47247_6126_1_837

omit hL in
@[reducible] noncomputable def ec47247_6126_1_871 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13955839661557492218057338388480) ec47247_6126_1_850

omit hL in
@[reducible] noncomputable def ec47247_6126_1_873 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_847

omit hL in
@[reducible] noncomputable def ec47247_6126_1_883 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44272185776902923959400) ec47247_6126_1_833

omit hL in
@[reducible] noncomputable def ec47247_6126_1_885 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13984853881228243318251780833280) ec47247_6126_1_836

omit hL in
@[reducible] noncomputable def ec47247_6126_1_912 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46519465538770930647838490744) ec47247_6126_1_868

omit hL in
@[reducible] noncomputable def ec47247_6126_1_913 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13955839661557492218057338388480) ec47247_6126_1_871

omit hL in
@[reducible] noncomputable def ec47247_6126_1_921 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_873

omit hL in
@[reducible] noncomputable def ec47247_6126_1_927 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1652828269004375827054000) ec47247_6126_1_867

omit hL in
@[reducible] noncomputable def ec47247_6126_1_931 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13984853881228243318251780833280) ec47247_6126_1_885

omit hL in
@[reducible] noncomputable def ec47247_6126_1_936 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44272185776902923959400) ec47247_6126_1_883

omit hL in
@[reducible] noncomputable def ec47247_6126_1_950 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1652828269004375827054000) ec47247_6126_1_927

omit hL in
@[reducible] noncomputable def ec47247_6126_1_954 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46519465538770930647838490744) ec47247_6126_1_912

omit hL in
@[reducible] noncomputable def ec47247_6126_1_955 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44272185776902923959400) ec47247_6126_1_936

omit hL in
@[reducible] noncomputable def ec47247_6126_1_962 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13984853881228243318251780833280) ec47247_6126_1_931

omit hL in
@[reducible] noncomputable def ec47247_6126_1_969 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13955839661557492218057338388480) ec47247_6126_1_913

omit hL in
@[reducible] noncomputable def ec47247_6126_1_976 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_921

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1016 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_976

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1017 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46519465538770930647838490744) ec47247_6126_1_954

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1019 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13955839661557492218057338388480) ec47247_6126_1_969

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1020 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1652828269004375827054000) ec47247_6126_1_950

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1062 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1016

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1063 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46519465538770930647838490744) ec47247_6126_1_1017

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1069 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1019

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1062

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1104

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1145

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2478 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2492 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec47247_6126_1_120) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec47247_6126_1_120 (ec47247_6126_1_2140 P) (ec47247_6126_1_2360 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2493 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec47247_6126_1_140) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_198 (ec47247_6126_1_2286 P) (ec47247_6126_1_2289 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2498 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_326 (ec47247_6126_1_2493 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2503 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13984853881228243318251780833280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13984853881228243318251780833280) ec47247_6126_1_708) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13984853881228243318251780833280) ec47247_6126_1_708 (ec47247_6126_1_893 P) (ec47247_6126_1_2465 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2504 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) → @ec47247_6126_1_75 P Int Int.instCommRing → @ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@ec47247_6126_1_75 P Int Int.instCommRing) (@ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j)) (ec47247_6126_1_928 P) (ec47247_6126_1_2099 P j)) (@ec47247_6126_1_75 P Int Int.instCommRing) (fun (x : @ec47247_6126_1_75 P Int Int.instCommRing) ↦ @ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j)) (ec47247_6126_1_2261 P j) (ec47247_6126_1_170 P j)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2505 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → @ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) ↦ ec47247_6126_1_2504 P j x

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2506 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → @ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) ↦ ec47247_6126_1_2504 P j y

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2509 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44272185776902923959400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44272185776902923959400) ec47247_6126_1_793) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44272185776902923959400) ec47247_6126_1_793 (ec47247_6126_1_1237 P) (ec47247_6126_1_2462 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2510 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 93038931077541861295676981284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 93038931077541861295676981284) ec47247_6126_1_723) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 93038931077541861295676981284) ec47247_6126_1_723 (ec47247_6126_1_893 P) (ec47247_6126_1_2471 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2514 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13955839661557492218057338388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13955839661557492218057338388480) ec47247_6126_1_850) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13955839661557492218057338388480) ec47247_6126_1_850 (ec47247_6126_1_956 P) (ec47247_6126_1_2473 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2515 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec47247_6126_1_250) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec47247_6126_1_250 (ec47247_6126_1_2286 P) (ec47247_6126_1_2342 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2516 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 93038931077541861295676981284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 93038931077541861295676981284) ec47247_6126_1_749) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 93038931077541861295676981284) ec47247_6126_1_749 (ec47247_6126_1_98 P) (ec47247_6126_1_2510 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2520 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec47247_6126_1_305 (ec47247_6126_1_2515 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2530 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46519465538770930647838490744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46519465538770930647838490744) ec47247_6126_1_742) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46519465538770930647838490744) ec47247_6126_1_742 (ec47247_6126_1_2073 P) (ec47247_6126_1_2446 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2531 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → Real → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → Real → Prop :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) ↦ ec47247_6126_1_2332 P C L A j x (ec47247_6126_1_2334 P C L A x y)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2533 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13984853881228243318251780833280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13984853881228243318251780833280) ec47247_6126_1_759) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13984853881228243318251780833280) ec47247_6126_1_759 (ec47247_6126_1_1237 P) (ec47247_6126_1_2503 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2534 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec47247_6126_1_231) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec47247_6126_1_231 (ec47247_6126_1_1756 P) (ec47247_6126_1_2492 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2535 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44272185776902923959400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44272185776902923959400) ec47247_6126_1_833) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44272185776902923959400) ec47247_6126_1_833 (ec47247_6126_1_1038 P) (ec47247_6126_1_2509 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2536 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1165404490108502524545525351840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_716) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1165404490108502524545525351840) ec47247_6126_1_716 (ec47247_6126_1_2073 P) (ec47247_6126_1_2454 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2538 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13955839661557492218057338388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13955839661557492218057338388480) ec47247_6126_1_871) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13955839661557492218057338388480) ec47247_6126_1_871 (ec47247_6126_1_893 P) (ec47247_6126_1_2514 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2543 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44272185776902923959400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44272185776902923959400) ec47247_6126_1_883) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44272185776902923959400) ec47247_6126_1_883 (ec47247_6126_1_98 P) (ec47247_6126_1_2535 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2544 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1652828269004375827054000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1652828269004375827054000) ec47247_6126_1_625) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1652828269004375827054000) ec47247_6126_1_625 (ec47247_6126_1_2395 P) (ec47247_6126_1_2315 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2546 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46519465538770930647838490744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46519465538770930647838490744) ec47247_6126_1_789) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46519465538770930647838490744) ec47247_6126_1_789 (ec47247_6126_1_956 P) (ec47247_6126_1_2530 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2547 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13984853881228243318251780833280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13984853881228243318251780833280) ec47247_6126_1_794) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13984853881228243318251780833280) ec47247_6126_1_794 (ec47247_6126_1_1038 P) (ec47247_6126_1_2533 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2550 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 93038931077541861295676981284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 93038931077541861295676981284) ec47247_6126_1_807) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 93038931077541861295676981284) ec47247_6126_1_807 (ec47247_6126_1_1768 P) (ec47247_6126_1_2516 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2551 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1652828269004375827054000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1652828269004375827054000) ec47247_6126_1_672) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1652828269004375827054000) ec47247_6126_1_672 (ec47247_6126_1_766 P) (ec47247_6126_1_2544 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2554 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13984853881228243318251780833280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13984853881228243318251780833280) ec47247_6126_1_836) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13984853881228243318251780833280) ec47247_6126_1_836 (ec47247_6126_1_98 P) (ec47247_6126_1_2547 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2557 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13955839661557492218057338388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13955839661557492218057338388480) ec47247_6126_1_913) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13955839661557492218057338388480) ec47247_6126_1_913 (ec47247_6126_1_1237 P) (ec47247_6126_1_2538 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2560 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec47247_6126_1_315) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec47247_6126_1_315 (ec47247_6126_1_1844 P) (ec47247_6126_1_2534 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2561 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46519465538770930647838490744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46519465538770930647838490744) ec47247_6126_1_837) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46519465538770930647838490744) ec47247_6126_1_837 (ec47247_6126_1_893 P) (ec47247_6126_1_2546 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2562 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44272185776902923959400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44272185776902923959400) ec47247_6126_1_936) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44272185776902923959400) ec47247_6126_1_936 (ec47247_6126_1_964 P) (ec47247_6126_1_2543 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2564 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1165404490108502524545525351840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_755) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1165404490108502524545525351840) ec47247_6126_1_755 (ec47247_6126_1_1783 P) (ec47247_6126_1_2536 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2565 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13984853881228243318251780833280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13984853881228243318251780833280) ec47247_6126_1_885) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13984853881228243318251780833280) ec47247_6126_1_885 (ec47247_6126_1_235 P) (ec47247_6126_1_2554 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2566 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13955839661557492218057338388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13955839661557492218057338388480) ec47247_6126_1_969) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13955839661557492218057338388480) ec47247_6126_1_969 (ec47247_6126_1_98 P) (ec47247_6126_1_2557 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2567 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1652828269004375827054000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1652828269004375827054000) ec47247_6126_1_725) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1652828269004375827054000) ec47247_6126_1_725 (ec47247_6126_1_835 P) (ec47247_6126_1_2551 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2570 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46519465538770930647838490744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46519465538770930647838490744) ec47247_6126_1_868) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46519465538770930647838490744) ec47247_6126_1_868 (ec47247_6126_1_98 P) (ec47247_6126_1_2561 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2574 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923959400) ec47247_6126_1_955 (ec47247_6126_1_2562 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2585 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → @ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) ↦ ec47247_6126_1_2268 P j (ec47247_6126_1_2505 P j x)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2587 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 93038931077541861295676981284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 93038931077541861295676981284) ec47247_6126_1_854) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 93038931077541861295676981284) ec47247_6126_1_854 (ec47247_6126_1_1197 P) (ec47247_6126_1_2550 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2589 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1165404490108502524545525351840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_781) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1165404490108502524545525351840) ec47247_6126_1_781 (ec47247_6126_1_956 P) (ec47247_6126_1_2564 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2591 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13955839661557492218057338388480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1019) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1019 (ec47247_6126_1_235 P) (ec47247_6126_1_2566 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2592 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1652828269004375827054000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1652828269004375827054000) ec47247_6126_1_745) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1652828269004375827054000) ec47247_6126_1_745 (ec47247_6126_1_806 P) (ec47247_6126_1_2567 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2595 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 93038931077541861295676981284) ec47247_6126_1_862 (ec47247_6126_1_2587 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2599 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec47247_6126_1_485) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec47247_6126_1_485 (ec47247_6126_1_1641 P) (ec47247_6126_1_2560 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2609 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13984853881228243318251780833280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13984853881228243318251780833280) ec47247_6126_1_931) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13984853881228243318251780833280) ec47247_6126_1_931 (ec47247_6126_1_964 P) (ec47247_6126_1_2565 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2611 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec47247_6126_1_362) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec47247_6126_1_362 (ec47247_6126_1_2394 P) (ec47247_6126_1_2458 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2613 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1652828269004375827054000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1652828269004375827054000) ec47247_6126_1_774) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1652828269004375827054000) ec47247_6126_1_774 (ec47247_6126_1_111 P) (ec47247_6126_1_2592 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2618 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2628 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec47247_6126_1_435 (ec47247_6126_1_2611 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2636 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13984853881228243318251780833280) ec47247_6126_1_962 (ec47247_6126_1_2609 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2649 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1165404490108502524545525351840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_847) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1165404490108502524545525351840) ec47247_6126_1_847 (ec47247_6126_1_893 P) (ec47247_6126_1_2589 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2650 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46519465538770930647838490744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46519465538770930647838490744) ec47247_6126_1_912) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46519465538770930647838490744) ec47247_6126_1_912 (ec47247_6126_1_1768 P) (ec47247_6126_1_2570 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2656 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1165404490108502524545525351840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_873) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1165404490108502524545525351840) ec47247_6126_1_873 (ec47247_6126_1_1237 P) (ec47247_6126_1_2649 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2659 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46519465538770930647838490744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46519465538770930647838490744) ec47247_6126_1_954) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46519465538770930647838490744) ec47247_6126_1_954 (ec47247_6126_1_1197 P) (ec47247_6126_1_2650 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2665 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1165404490108502524545525351840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_921) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1165404490108502524545525351840) ec47247_6126_1_921 (ec47247_6126_1_1038 P) (ec47247_6126_1_2656 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2667 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1165404490108502524545525351840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_976) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1165404490108502524545525351840) ec47247_6126_1_976 (ec47247_6126_1_98 P) (ec47247_6126_1_2665 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2668 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46519465538770930647838490744) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46519465538770930647838490744) ec47247_6126_1_1017) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46519465538770930647838490744) ec47247_6126_1_1017 (ec47247_6126_1_1668 P) (ec47247_6126_1_2659 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2675 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2686 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1652828269004375827054000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1652828269004375827054000) ec47247_6126_1_844) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1652828269004375827054000) ec47247_6126_1_844 (ec47247_6126_1_2305 P) (ec47247_6126_1_2613 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2689 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1652828269004375827054000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1652828269004375827054000) ec47247_6126_1_867) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1652828269004375827054000) ec47247_6126_1_867 (ec47247_6126_1_255 P) (ec47247_6126_1_2686 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2690 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) ec47247_6126_1_541) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) ec47247_6126_1_541 (ec47247_6126_1_2394 P) (ec47247_6126_1_2599 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2691 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1165404490108502524545525351840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1016) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1016 (ec47247_6126_1_1768 P) (ec47247_6126_1_2667 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2693 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 104) ec47247_6126_1_622 (ec47247_6126_1_2690 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2703 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1652828269004375827054000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1652828269004375827054000) ec47247_6126_1_927) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1652828269004375827054000) ec47247_6126_1_927 ec47247_6126_1_103 (ec47247_6126_1_2689 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2706 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1165404490108502524545525351840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1062) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1062 (ec47247_6126_1_1197 P) (ec47247_6126_1_2691 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2708 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → @ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) ↦ ec47247_6126_1_2265 P j (ec47247_6126_1_2504 P j (ec47247_6126_1_1010 P x)) (ec47247_6126_1_2506 P j y)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2709 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1165404490108502524545525351840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1104 (ec47247_6126_1_964 P) (ec47247_6126_1_2706 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2711 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1165404490108502524545525351840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1145) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1145 (ec47247_6126_1_1668 P) (ec47247_6126_1_2709 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2713 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1652828269004375827054000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1652828269004375827054000) ec47247_6126_1_950) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1652828269004375827054000) ec47247_6126_1_950 (ec47247_6126_1_2287 P) (ec47247_6126_1_2703 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2715 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1165404490108502524545525351840) ec47247_6126_1_1192 (ec47247_6126_1_2711 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2732 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_4016 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) ↦ ec47247_6126_1_1894 P x y

omit hL in
@[reducible] noncomputable def ec47247_6126_1_4017 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) ↦ ec47247_6126_1_1611 P x y

omit hL in
@[reducible] noncomputable def ec47247_6126_1_4018 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_6126_1_1041 P) A) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (x : Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_6126_1_1041 P) A)) ↦ @OAI.NumberTheory.ABC.Transport.Box.val (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L (@Prod.fst.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_6126_1_1041 P) A) x)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_4019 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_6126_1_1041 P) A) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (x : Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_6126_1_1041 P) A)) ↦ ec47247_6126_1_1004 P (ec47247_6126_1_4018 P C L A x)

end

@[reducible] noncomputable def ec47247_6950_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7428) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_6 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec47247_6950_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619560) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_10 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec47247_6950_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 553406695424) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 496) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076416004) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_44 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (L : Real) → Fintype.{0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @OAI.NumberTheory.ABC.Transport.Box.instFintype (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L

@[reducible] noncomputable def ec47247_6950_1_46 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec47247_6950_1_50 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (L : Real) → {β : Type} → Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) β → OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ @Prod.fst.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L)

@[reducible] noncomputable def ec47247_6950_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076416004) ec47247_6950_1_34

@[reducible] noncomputable def ec47247_6950_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec47247_6950_1_39

@[reducible] noncomputable def ec47247_6950_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec47247_6950_1_8

@[reducible] noncomputable def ec47247_6950_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec47247_6950_1_25

@[reducible] noncomputable def ec47247_6950_1_57 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_31 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

@[reducible] noncomputable def ec47247_6950_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec47247_6950_1_0

@[reducible] noncomputable def ec47247_6950_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619560) ec47247_6950_1_7

@[reducible] noncomputable def ec47247_6950_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7428) ec47247_6950_1_3

@[reducible] noncomputable def ec47247_6950_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec47247_6950_1_14

@[reducible] noncomputable def ec47247_6950_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) ec47247_6950_1_27

@[reducible] noncomputable def ec47247_6950_1_63 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_5 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec47247_6950_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec47247_6950_1_26

@[reducible] noncomputable def ec47247_6950_1_65 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (L : Real) → (β : Type) → [Fintype.{0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L)] → [Fintype.{0} β] → Fintype.{0} (Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) β) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ instFintypeProd.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L)

@[reducible] noncomputable def ec47247_6950_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 553406695424) ec47247_6950_1_11

@[reducible] noncomputable def ec47247_6950_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec47247_6950_1_15

@[reducible] noncomputable def ec47247_6950_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) ec47247_6950_1_38

@[reducible] noncomputable def ec47247_6950_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec47247_6950_1_19

@[reducible] noncomputable def ec47247_6950_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec47247_6950_1_28

@[reducible] noncomputable def ec47247_6950_1_72 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Type → Type :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L)

@[reducible] noncomputable def ec47247_6950_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec47247_6950_1_23

@[reducible] noncomputable def ec47247_6950_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec47247_6950_1_33

@[reducible] noncomputable def ec47247_6950_1_75 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6950_1_10 P)

@[reducible] noncomputable def ec47247_6950_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 496) ec47247_6950_1_18

@[reducible] noncomputable def ec47247_6950_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec47247_6950_1_36

@[reducible] noncomputable def ec47247_6950_1_79 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec47247_6950_1_28 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec47247_6950_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec47247_6950_1_28

@[reducible] noncomputable def ec47247_6950_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) ec47247_6950_1_37

@[reducible] noncomputable def ec47247_6950_1_82 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec47247_6950_1_0 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec47247_6950_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) ec47247_6950_1_0

@[reducible] noncomputable def ec47247_6950_1_86 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec47247_6950_1_46 P)

@[reducible] noncomputable def ec47247_6950_1_106 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec47247_6950_1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec47247_6950_1_71) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec47247_6950_1_71

@[reducible] noncomputable def ec47247_6950_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619560) ec47247_6950_1_59

@[reducible] noncomputable def ec47247_6950_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec47247_6950_1_54

@[reducible] noncomputable def ec47247_6950_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 553406695424) ec47247_6950_1_66

@[reducible] noncomputable def ec47247_6950_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) ec47247_6950_1_80

@[reducible] noncomputable def ec47247_6950_1_113 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec47247_6950_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec47247_6950_1_58) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) ec47247_6950_1_58

@[reducible] noncomputable def ec47247_6950_1_115 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec47247_6950_1_75 P)

@[reducible] noncomputable def ec47247_6950_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec47247_6950_1_56

@[reducible] noncomputable def ec47247_6950_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 496) ec47247_6950_1_76

@[reducible] noncomputable def ec47247_6950_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec47247_6950_1_61

@[reducible] noncomputable def ec47247_6950_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) ec47247_6950_1_68

@[reducible] noncomputable def ec47247_6950_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec47247_6950_1_73

@[reducible] noncomputable def ec47247_6950_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7428) ec47247_6950_1_60

@[reducible] noncomputable def ec47247_6950_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec47247_6950_1_74

@[reducible] noncomputable def ec47247_6950_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec47247_6950_1_58

@[reducible] noncomputable def ec47247_6950_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec47247_6950_1_69

@[reducible] noncomputable def ec47247_6950_1_130 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec47247_6950_1_75 P)

@[reducible] noncomputable def ec47247_6950_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) ec47247_6950_1_62

@[reducible] noncomputable def ec47247_6950_1_132 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6950_1_57 P)

@[reducible] noncomputable def ec47247_6950_1_133 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6950_1_63 P)

@[reducible] noncomputable def ec47247_6950_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec47247_6950_1_71

@[reducible] noncomputable def ec47247_6950_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 496) ec47247_6950_1_117

@[reducible] noncomputable def ec47247_6950_1_177 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec47247_6950_1_133 P)

@[reducible] noncomputable def ec47247_6950_1_184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) ec47247_6950_1_112

@[reducible] noncomputable def ec47247_6950_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619560) ec47247_6950_1_107

@[reducible] noncomputable def ec47247_6950_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) ec47247_6950_1_119

@[reducible] noncomputable def ec47247_6950_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec47247_6950_1_124

@[reducible] noncomputable def ec47247_6950_1_201 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48354404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48354404) (nat_lit 1) ec47247_6950_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48354404))

@[reducible] noncomputable def ec47247_6950_1_205 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) (nat_lit 1) ec47247_6950_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000))

@[reducible] noncomputable def ec47247_6950_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) ec47247_6950_1_131

@[reducible] noncomputable def ec47247_6950_1_212 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec47247_6950_1_127 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec47247_6950_1_127

@[reducible] noncomputable def ec47247_6950_1_216 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec47247_6950_1_132 P)

@[reducible] noncomputable def ec47247_6950_1_217 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec47247_6950_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6950_1_134

@[reducible] noncomputable def ec47247_6950_1_226 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (ec47247_6950_1_63 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec47247_6950_1_231 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024))

@[reducible] noncomputable def ec47247_6950_1_238 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec47247_6950_1_241 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) ec47247_6950_1_191

@[reducible] noncomputable def ec47247_6950_1_243 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124))

@[reducible] noncomputable def ec47247_6950_1_245 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85774360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 85774360) (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 85774360))

@[reducible] noncomputable def ec47247_6950_1_247 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700))

@[reducible] noncomputable def ec47247_6950_1_248 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 553406695424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 553406695424) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 553406695424) (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 553406695424))

@[reducible] noncomputable def ec47247_6950_1_254 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec47247_6950_1_255 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232))

@[reducible] noncomputable def ec47247_6950_1_256 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec47247_6950_1_257 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec47247_6950_1_270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 496) ec47247_6950_1_171

@[reducible] noncomputable def ec47247_6950_1_271 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212))

@[reducible] noncomputable def ec47247_6950_1_276 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7428) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7428) (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7428))

@[reducible] noncomputable def ec47247_6950_1_278 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 540911616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 540911616) (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 540911616))

@[reducible] noncomputable def ec47247_6950_1_279 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619560) ec47247_6950_1_189

@[reducible] noncomputable def ec47247_6950_1_285 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619560) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619560) (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 221360928884514619560))

@[reducible] noncomputable def ec47247_6950_1_288 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076416004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076416004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076416004) (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076416004))

@[reducible] noncomputable def ec47247_6950_1_295 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6950_1_63 P)

@[reducible] noncomputable def ec47247_6950_1_299 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) ec47247_6950_1_241

@[reducible] noncomputable def ec47247_6950_1_321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619560) ec47247_6950_1_279

@[reducible] noncomputable def ec47247_6950_1_329 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 496) ec47247_6950_1_270

@[reducible] noncomputable def ec47247_6950_1_337 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (ec47247_6950_1_63 P)

@[reducible] noncomputable def ec47247_6950_1_343 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) ec47247_6950_1_299

@[reducible] noncomputable def ec47247_6950_1_350 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_293 (ec47247_6950_1_10 P)

@[reducible] noncomputable def ec47247_6950_1_354 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619560) ec47247_6950_1_321

@[reducible] noncomputable def ec47247_6950_1_358 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 496) ec47247_6950_1_329

@[reducible] noncomputable def ec47247_6950_1_371 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) ec47247_6950_1_343

@[reducible] noncomputable def ec47247_6950_1_372 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 496) ec47247_6950_1_358

@[reducible] noncomputable def ec47247_6950_1_377 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec47247_6950_1_15) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec47247_6950_1_15 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6950_1_226 P)

@[reducible] noncomputable def ec47247_6950_1_378 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619560) ec47247_6950_1_354

@[reducible] noncomputable def ec47247_6950_1_382 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6950_1_372

@[reducible] noncomputable def ec47247_6950_1_395 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) ec47247_6950_1_371

@[reducible] noncomputable def ec47247_6950_1_397 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec47247_6950_1_28) :=
  ec47247_6950_1_79 ec47247_6950_1_48 ec47247_6950_1_243

@[reducible] noncomputable def ec47247_6950_1_398 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec47247_6950_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec47247_6950_1_19 ec47247_6950_1_45 ec47247_6950_1_238

@[reducible] noncomputable def ec47247_6950_1_399 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec47247_6950_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec47247_6950_1_25 ec47247_6950_1_41 ec47247_6950_1_255

@[reducible] noncomputable def ec47247_6950_1_400 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 540911616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) ec47247_6950_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 540911616) ec47247_6950_1_27 ec47247_6950_1_43 ec47247_6950_1_278

@[reducible] noncomputable def ec47247_6950_1_401 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec47247_6950_1_0) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_82 (ec47247_6950_1_46 P) ec47247_6950_1_271

@[reducible] noncomputable def ec47247_6950_1_402 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7428) ec47247_6950_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7428) ec47247_6950_1_3 ec47247_6950_1_43 ec47247_6950_1_276

@[reducible] noncomputable def ec47247_6950_1_403 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec47247_6950_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec47247_6950_1_33 ec47247_6950_1_102 ec47247_6950_1_205

@[reducible] noncomputable def ec47247_6950_1_404 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_350 P ec47247_6950_1_53

@[reducible] noncomputable def ec47247_6950_1_405 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48354404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) ec47247_6950_1_38) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48354404) ec47247_6950_1_38 ec47247_6950_1_102 ec47247_6950_1_201

@[reducible] noncomputable def ec47247_6950_1_406 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_350 P ec47247_6950_1_51

@[reducible] noncomputable def ec47247_6950_1_410 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) ec47247_6950_1_395

@[reducible] noncomputable def ec47247_6950_1_415 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_337 P ec47247_6950_1_153

@[reducible] noncomputable def ec47247_6950_1_416 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6950_1_406 P)

@[reducible] noncomputable def ec47247_6950_1_417 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6950_1_404 P)

@[reducible] noncomputable def ec47247_6950_1_420 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec47247_6950_1_415 P)

@[reducible] noncomputable def ec47247_6950_1_422 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec47247_6950_1_0) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_82 (ec47247_6950_1_133 P) ec47247_6950_1_271

@[reducible] noncomputable def ec47247_6950_1_423 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) ec47247_6950_1_410

@[reducible] noncomputable def ec47247_6950_1_425 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_5 (ec47247_6950_1_406 P)

@[reducible] noncomputable def ec47247_6950_1_432 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_295 P ec47247_6950_1_234

@[reducible] noncomputable def ec47247_6950_1_438 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec47247_6950_1_337 P (@ec47247_6950_1_2 (@ec47247_6950_1_42 (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance))))

@[reducible] noncomputable def ec47247_6950_1_439 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec47247_6950_1_28) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_79 (ec47247_6950_1_132 P) ec47247_6950_1_243

@[reducible] noncomputable def ec47247_6950_1_440 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85774360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) ec47247_6950_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 85774360) ec47247_6950_1_37 ec47247_6950_1_143 ec47247_6950_1_245

@[reducible] noncomputable def ec47247_6950_1_441 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec47247_6950_1_425 P)

@[reducible] noncomputable def ec47247_6950_1_443 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec47247_6950_1_417 P)

@[reducible] noncomputable def ec47247_6950_1_448 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec47247_6950_1_67 (ec47247_6950_1_377 P)

@[reducible] noncomputable def ec47247_6950_1_453 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6950_1_420 P)

@[reducible] noncomputable def ec47247_6950_1_459 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) ec47247_6950_1_423

@[reducible] noncomputable def ec47247_6950_1_465 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6950_1_441 P)

@[reducible] noncomputable def ec47247_6950_1_505 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 496) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 496) (nat_lit 1) (ec47247_6950_1_453 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 496))

@[reducible] noncomputable def ec47247_6950_1_511 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec47247_6950_1_56) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec47247_6950_1_56 ec47247_6950_1_47 ec47247_6950_1_399

@[reducible] noncomputable def ec47247_6950_1_514 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7428) ec47247_6950_1_60) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7428) ec47247_6950_1_60 ec47247_6950_1_47 ec47247_6950_1_402

@[reducible] noncomputable def ec47247_6950_1_516 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec47247_6950_1_74) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec47247_6950_1_74 ec47247_6950_1_45 ec47247_6950_1_403

@[reducible] noncomputable def ec47247_6950_1_519 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48354404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) ec47247_6950_1_68) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48354404) ec47247_6950_1_68 ec47247_6950_1_45 ec47247_6950_1_405

@[reducible] noncomputable def ec47247_6950_1_537 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_337 P ec47247_6950_1_392

@[reducible] noncomputable def ec47247_6950_1_540 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 540911616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) ec47247_6950_1_62) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 540911616) ec47247_6950_1_62 (ec47247_6950_1_133 P) ec47247_6950_1_400

@[reducible] noncomputable def ec47247_6950_1_541 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec47247_6950_1_537 P)

@[reducible] noncomputable def ec47247_6950_1_544 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_295 P ec47247_6950_1_419

@[reducible] noncomputable def ec47247_6950_1_545 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec47247_6950_1_58) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_113 (ec47247_6950_1_46 P) (ec47247_6950_1_422 P)

@[reducible] noncomputable def ec47247_6950_1_551 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec47247_6950_1_71) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_106 (ec47247_6950_1_75 P) (ec47247_6950_1_439 P)

@[reducible] noncomputable def ec47247_6950_1_554 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6950_1_544 P)

@[reducible] noncomputable def ec47247_6950_1_557 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec47247_6950_1_544 P)

@[reducible] noncomputable def ec47247_6950_1_559 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6950_1_544 P)

@[reducible] noncomputable def ec47247_6950_1_560 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6950_1_541 P)

@[reducible] noncomputable def ec47247_6950_1_562 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec47247_6950_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec47247_6950_1_36 ec47247_6950_1_414 ec47247_6950_1_256

@[reducible] noncomputable def ec47247_6950_1_563 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (ec47247_6950_1_541 P) → Type :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_6950_1_541 P)

@[reducible] noncomputable def ec47247_6950_1_564 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (self : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (ec47247_6950_1_541 P)) → Fintype.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_6950_1_541 P) self) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.fin P C (ec47247_6950_1_541 P)

@[reducible] noncomputable def ec47247_6950_1_567 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec47247_6950_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) ec47247_6950_1_14 ec47247_6950_1_414 ec47247_6950_1_247

@[reducible] noncomputable def ec47247_6950_1_568 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec47247_6950_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec47247_6950_1_23 ec47247_6950_1_414 ec47247_6950_1_257

@[reducible] noncomputable def ec47247_6950_1_569 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec47247_6950_1_559 P)

@[reducible] noncomputable def ec47247_6950_1_571 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec47247_6950_1_39) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) ec47247_6950_1_39 (ec47247_6950_1_417 P) ec47247_6950_1_231

@[reducible] noncomputable def ec47247_6950_1_574 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) (ec47247_6950_1_544 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec47247_6950_1_578 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7428) ec47247_6950_1_123 ec47247_6950_1_514

@[reducible] noncomputable def ec47247_6950_1_584 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec47247_6950_1_116 ec47247_6950_1_511

@[reducible] noncomputable def ec47247_6950_1_594 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec47247_6950_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec47247_6950_1_8 ec47247_6950_1_457 ec47247_6950_1_254

@[reducible] noncomputable def ec47247_6950_1_596 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619560) ec47247_6950_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619560) ec47247_6950_1_7 (ec47247_6950_1_465 P) ec47247_6950_1_285

@[reducible] noncomputable def ec47247_6950_1_598 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec47247_6950_1_28) :=
  ec47247_6950_1_79 ec47247_6950_1_480 ec47247_6950_1_243

@[reducible] noncomputable def ec47247_6950_1_601 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_212 (ec47247_6950_1_545 P)

@[reducible] noncomputable def ec47247_6950_1_609 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec47247_6950_1_124) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec47247_6950_1_124 ec47247_6950_1_41 ec47247_6950_1_516

@[reducible] noncomputable def ec47247_6950_1_613 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec47247_6950_1_77 ec47247_6950_1_562

@[reducible] noncomputable def ec47247_6950_1_614 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_217 (ec47247_6950_1_551 P)

@[reducible] noncomputable def ec47247_6950_1_633 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec47247_6950_1_73) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec47247_6950_1_73 ec47247_6950_1_47 ec47247_6950_1_568

@[reducible] noncomputable def ec47247_6950_1_634 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec47247_6950_1_55 ec47247_6950_1_594

@[reducible] noncomputable def ec47247_6950_1_639 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec47247_6950_1_69) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec47247_6950_1_69 ec47247_6950_1_414 ec47247_6950_1_398

@[reducible] noncomputable def ec47247_6950_1_640 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec47247_6950_1_61) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) ec47247_6950_1_61 ec47247_6950_1_47 ec47247_6950_1_567

@[reducible] noncomputable def ec47247_6950_1_643 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec47247_6950_1_58) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_113 (ec47247_6950_1_417 P) (ec47247_6950_1_401 P)

@[reducible] noncomputable def ec47247_6950_1_645 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec47247_6950_1_26) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec47247_6950_1_26 (ec47247_6950_1_63 P) (ec47247_6950_1_574 P)

@[reducible] noncomputable def ec47247_6950_1_646 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec47247_6950_1_54) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) ec47247_6950_1_54 (ec47247_6950_1_75 P) (ec47247_6950_1_571 P)

@[reducible] noncomputable def ec47247_6950_1_649 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 553406695424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 553406695424) ec47247_6950_1_11) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 553406695424) ec47247_6950_1_11 (ec47247_6950_1_544 P) ec47247_6950_1_248

@[reducible] noncomputable def ec47247_6950_1_651 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076416004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076416004) ec47247_6950_1_34) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076416004) ec47247_6950_1_34 (ec47247_6950_1_544 P) ec47247_6950_1_288

@[reducible] noncomputable def ec47247_6950_1_656 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_293 (ec47247_6950_1_541 P) ec47247_6950_1_70

@[reducible] noncomputable def ec47247_6950_1_658 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85774360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) ec47247_6950_1_80) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 85774360) ec47247_6950_1_80 ec47247_6950_1_414 ec47247_6950_1_440

@[reducible] noncomputable def ec47247_6950_1_664 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6950_1_656 P)

@[reducible] noncomputable def ec47247_6950_1_666 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec47247_6950_1_71) :=
  ec47247_6950_1_106 ec47247_6950_1_480 ec47247_6950_1_397

@[reducible] noncomputable def ec47247_6950_1_674 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec47247_6950_1_199 ec47247_6950_1_609

@[reducible] noncomputable def ec47247_6950_1_681 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec47247_6950_1_64 (ec47247_6950_1_645 P)

@[reducible] noncomputable def ec47247_6950_1_690 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec47247_6950_1_121 ec47247_6950_1_633

@[reducible] noncomputable def ec47247_6950_1_691 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076416004) ec47247_6950_1_52 (ec47247_6950_1_651 P)

@[reducible] noncomputable def ec47247_6950_1_694 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec47247_6950_1_71) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_106 (ec47247_6950_1_132 P) ec47247_6950_1_598

@[reducible] noncomputable def ec47247_6950_1_700 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec47247_6950_1_118 ec47247_6950_1_640

@[reducible] noncomputable def ec47247_6950_1_701 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec47247_6950_1_128 ec47247_6950_1_639

@[reducible] noncomputable def ec47247_6950_1_717 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_212 (ec47247_6950_1_643 P)

@[reducible] noncomputable def ec47247_6950_1_722 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 496) ec47247_6950_1_18) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 496) ec47247_6950_1_18 (ec47247_6950_1_432 P) (ec47247_6950_1_505 P)

@[reducible] noncomputable def ec47247_6950_1_728 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec47247_6950_1_108 (ec47247_6950_1_646 P)

@[reducible] noncomputable def ec47247_6950_1_736 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48354404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) ec47247_6950_1_119) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48354404) ec47247_6950_1_119 ec47247_6950_1_414 ec47247_6950_1_519

@[reducible] noncomputable def ec47247_6950_1_744 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec47247_6950_1_217 ec47247_6950_1_666

@[reducible] noncomputable def ec47247_6950_1_755 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_217 (ec47247_6950_1_694 P)

@[reducible] noncomputable def ec47247_6950_1_766 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619560) ec47247_6950_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619560) ec47247_6950_1_59 (ec47247_6950_1_425 P) (ec47247_6950_1_596 P)

@[reducible] noncomputable def ec47247_6950_1_773 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48354404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) ec47247_6950_1_191) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48354404) ec47247_6950_1_191 ec47247_6950_1_41 ec47247_6950_1_736

@[reducible] noncomputable def ec47247_6950_1_776 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 540911616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) ec47247_6950_1_131) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 540911616) ec47247_6950_1_131 (ec47247_6950_1_559 P) (ec47247_6950_1_540 P)

@[reducible] noncomputable def ec47247_6950_1_782 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 540911616) ec47247_6950_1_210 (ec47247_6950_1_776 P)

@[reducible] noncomputable def ec47247_6950_1_794 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 553406695424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 553406695424) ec47247_6950_1_66) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 553406695424) ec47247_6950_1_66 (ec47247_6950_1_559 P) (ec47247_6950_1_649 P)

@[reducible] noncomputable def ec47247_6950_1_795 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48354404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) ec47247_6950_1_241) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48354404) ec47247_6950_1_241 ec47247_6950_1_47 ec47247_6950_1_773

@[reducible] noncomputable def ec47247_6950_1_800 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85774360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) ec47247_6950_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 85774360) ec47247_6950_1_112 (ec47247_6950_1_559 P) ec47247_6950_1_658

@[reducible] noncomputable def ec47247_6950_1_806 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 553406695424) ec47247_6950_1_110 (ec47247_6950_1_794 P)

@[reducible] noncomputable def ec47247_6950_1_822 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 85774360) ec47247_6950_1_184 (ec47247_6950_1_800 P)

@[reducible] noncomputable def ec47247_6950_1_835 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619560) ec47247_6950_1_107) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619560) ec47247_6950_1_107 (ec47247_6950_1_560 P) (ec47247_6950_1_766 P)

@[reducible] noncomputable def ec47247_6950_1_836 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 496) ec47247_6950_1_76) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 496) ec47247_6950_1_76 (ec47247_6950_1_664 P) (ec47247_6950_1_722 P)

@[reducible] noncomputable def ec47247_6950_1_843 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48354404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) ec47247_6950_1_299) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48354404) ec47247_6950_1_299 (ec47247_6950_1_416 P) ec47247_6950_1_795

@[reducible] noncomputable def ec47247_6950_1_846 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48354404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) ec47247_6950_1_343) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48354404) ec47247_6950_1_343 (ec47247_6950_1_46 P) (ec47247_6950_1_843 P)

@[reducible] noncomputable def ec47247_6950_1_853 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619560) ec47247_6950_1_189) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619560) ec47247_6950_1_189 (ec47247_6950_1_544 P) (ec47247_6950_1_835 P)

@[reducible] noncomputable def ec47247_6950_1_855 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 496) ec47247_6950_1_117) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 496) ec47247_6950_1_117 (ec47247_6950_1_560 P) (ec47247_6950_1_836 P)

@[reducible] noncomputable def ec47247_6950_1_863 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 496) ec47247_6950_1_171) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 496) ec47247_6950_1_171 (ec47247_6950_1_63 P) (ec47247_6950_1_855 P)

@[reducible] noncomputable def ec47247_6950_1_869 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619560) ec47247_6950_1_279) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619560) ec47247_6950_1_279 (ec47247_6950_1_406 P) (ec47247_6950_1_853 P)

@[reducible] noncomputable def ec47247_6950_1_870 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48354404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) ec47247_6950_1_371) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48354404) ec47247_6950_1_371 ec47247_6950_1_480 (ec47247_6950_1_846 P)

@[reducible] noncomputable def ec47247_6950_1_874 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619560) ec47247_6950_1_321) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619560) ec47247_6950_1_321 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6950_1_869 P)

@[reducible] noncomputable def ec47247_6950_1_876 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48354404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) ec47247_6950_1_395) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48354404) ec47247_6950_1_395 (ec47247_6950_1_132 P) (ec47247_6950_1_870 P)

@[reducible] noncomputable def ec47247_6950_1_878 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 496) ec47247_6950_1_270) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 496) ec47247_6950_1_270 (ec47247_6950_1_544 P) (ec47247_6950_1_863 P)

@[reducible] noncomputable def ec47247_6950_1_880 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619560) ec47247_6950_1_354) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619560) ec47247_6950_1_354 (ec47247_6950_1_63 P) (ec47247_6950_1_874 P)

@[reducible] noncomputable def ec47247_6950_1_886 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619560) ec47247_6950_1_378 (ec47247_6950_1_880 P)

@[reducible] noncomputable def ec47247_6950_1_899 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 496) ec47247_6950_1_329) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 496) ec47247_6950_1_329 (ec47247_6950_1_404 P) (ec47247_6950_1_878 P)

@[reducible] noncomputable def ec47247_6950_1_901 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48354404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) ec47247_6950_1_410) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48354404) ec47247_6950_1_410 (ec47247_6950_1_417 P) (ec47247_6950_1_876 P)

@[reducible] noncomputable def ec47247_6950_1_903 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 496) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 496) ec47247_6950_1_358) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 496) ec47247_6950_1_358 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6950_1_899 P)

@[reducible] noncomputable def ec47247_6950_1_907 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 496) ec47247_6950_1_372 (ec47247_6950_1_903 P)

@[reducible] noncomputable def ec47247_6950_1_913 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48354404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48354404) ec47247_6950_1_423) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48354404) ec47247_6950_1_423 (ec47247_6950_1_75 P) (ec47247_6950_1_901 P)

@[reducible] noncomputable def ec47247_6950_1_924 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48354404) ec47247_6950_1_459 (ec47247_6950_1_913 P)

@[reducible] noncomputable def ec47247_6950_1_1072 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (ec47247_6950_1_541 P)) → Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (ec47247_6950_1_563 P C A) → OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (ec47247_6950_1_541 P)) ↦ @ec47247_6950_1_50 P L (ec47247_6950_1_563 P C A)

@[reducible] noncomputable def ec47247_6950_1_1073 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (ec47247_6950_1_541 P)) → Fintype.{0} (Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (ec47247_6950_1_563 P C A)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (ec47247_6950_1_541 P)) ↦ @ec47247_6950_1_65 P L (ec47247_6950_1_563 P C A) (ec47247_6950_1_44 P L) (ec47247_6950_1_564 P C A)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TranslationPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Central translation of the padding list

Expand from a small box to a scale where the target translation can
be realized by matching. Return along the translated boxes. The
connections to the padding list then give simultaneous central
translations respecting the helper congruences. All channels use
the same list, independent of the values to be translated.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion OAI.NumberTheory.ABC.Decoder Real

attribute [local instance] s_ne_zero

@[expose] def translationBound (P : ProbeParameters) := exp (-(P.σ.S ^ 220))

variable {P : ProbeParameters}

/-- A mask list distributing uniformly over the given box (for the
pad scale), allowing simultaneous transport to the central translate
prescribed at each label. -/
structure CentralTransport (C : Setup P) (L : ℝ) (e : ℕ) where
  I : Type
  [fin : Fintype I]
  [nonempty : Nonempty I]
  card : Fintype.card I ≤ C.q ^ e
  mask : I → Box P.s L
  even : EvenFibers mask
  trip (y) (hy : Admissible P y) :
    CongruentTransport C (fun _ i => (mask i).val)
      (fun a i => central P.s (y a) * (mask i).val) (translationBound P)

attribute [instance] CentralTransport.fin CentralTransport.nonempty

@[reducible] noncomputable def ec86419_1889_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) (nat_lit 1)

@[reducible] noncomputable def ec86419_1889_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec86419_1889_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec86419_1889_1_28 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec86419_1889_1_33 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec86419_1889_1_37 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)

@[reducible] noncomputable def ec86419_1889_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec86419_1889_1_17

@[reducible] noncomputable def ec86419_1889_1_43 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_1889_1_28 P)

@[reducible] noncomputable def ec86419_1889_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_3

@[reducible] noncomputable def ec86419_1889_1_48 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_14 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

@[reducible] noncomputable def ec86419_1889_1_52 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)

@[reducible] noncomputable def ec86419_1889_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec86419_1889_1_9

@[reducible] noncomputable def ec86419_1889_1_67 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_1889_1_52 P)

@[reducible] noncomputable def ec86419_1889_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_47

@[reducible] noncomputable def ec86419_1889_1_70 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_1889_1_48 P)

@[reducible] noncomputable def ec86419_1889_1_77 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) (nat_lit 1) ec86419_1889_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6182055054796583236092))

@[reducible] noncomputable def ec86419_1889_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_69

@[reducible] noncomputable def ec86419_1889_1_84 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec86419_1889_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec86419_1889_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_80

@[reducible] noncomputable def ec86419_1889_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_86

@[reducible] noncomputable def ec86419_1889_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_101

@[reducible] noncomputable def ec86419_1889_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_104

@[reducible] noncomputable def ec86419_1889_1_109 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_68 ec86419_1889_1_71 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec86419_1889_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_107

@[reducible] noncomputable def ec86419_1889_1_113 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec86419_1889_1_25)))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)

@[reducible] noncomputable def ec86419_1889_1_118 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_31 (ec86419_1889_1_22 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec86419_1889_1_28 P) ec86419_1889_1_46

@[reducible] noncomputable def ec86419_1889_1_119 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_3 ec86419_1889_1_57 ec86419_1889_1_77

@[reducible] noncomputable def ec86419_1889_1_121 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec86419_1889_1_117

@[reducible] noncomputable def ec86419_1889_1_123 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec86419_1889_1_118 P)

@[reducible] noncomputable def ec86419_1889_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_111

@[reducible] noncomputable def ec86419_1889_1_126 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_1889_1_118 P)

@[reducible] noncomputable def ec86419_1889_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_124

@[reducible] noncomputable def ec86419_1889_1_130 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_1889_1_123 P)

@[reducible] noncomputable def ec86419_1889_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_129

@[reducible] noncomputable def ec86419_1889_1_135 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Transport.Expansion.level (ec86419_1889_1_48 P) (ec86419_1889_1_121 P)

@[reducible] noncomputable def ec86419_1889_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_132

@[reducible] noncomputable def ec86419_1889_1_140 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_68 (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec86419_1889_1_141 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_68 ec86419_1889_1_112 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec86419_1889_1_142 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_82 (ec86419_1889_1_109 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)

@[reducible] noncomputable def ec86419_1889_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_136

@[reducible] noncomputable def ec86419_1889_1_145 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_1889_1_141 P)

@[reducible] noncomputable def ec86419_1889_1_146 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_68 ec86419_1889_1_127 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec86419_1889_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_144

@[reducible] noncomputable def ec86419_1889_1_149 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec86419_1889_1_146 P)

@[reducible] noncomputable def ec86419_1889_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_147

@[reducible] noncomputable def ec86419_1889_1_151 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (ec86419_1889_1_141 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec86419_1889_1_152 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_1889_1_149 P)

@[reducible] noncomputable def ec86419_1889_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_150

@[reducible] noncomputable def ec86419_1889_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_154

@[reducible] noncomputable def ec86419_1889_1_158 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_82 (ec86419_1889_1_141 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)

@[reducible] noncomputable def ec86419_1889_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_156

@[reducible] noncomputable def ec86419_1889_1_161 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_68 (ec86419_1889_1_141 P) (ec86419_1889_1_52 P)

@[reducible] noncomputable def ec86419_1889_1_163 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec86419_1889_1_17) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec86419_1889_1_17 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec86419_1889_1_151 P)

@[reducible] noncomputable def ec86419_1889_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_159

@[reducible] noncomputable def ec86419_1889_1_165 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec86419_1889_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec86419_1889_1_9 ec86419_1889_1_133 ec86419_1889_1_84

@[reducible] noncomputable def ec86419_1889_1_166 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_68 (ec86419_1889_1_149 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec86419_1889_1_167 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_1889_1_161 P)

@[reducible] noncomputable def ec86419_1889_1_168 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_1889_1_166 P)

@[reducible] noncomputable def ec86419_1889_1_169 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_100 (ec86419_1889_1_106 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec86419_1889_1_90)

@[reducible] noncomputable def ec86419_1889_1_170 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_100 (ec86419_1889_1_106 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec86419_1889_1_90)

@[reducible] noncomputable def ec86419_1889_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_164

@[reducible] noncomputable def ec86419_1889_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_171

@[reducible] noncomputable def ec86419_1889_1_173 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec86419_1889_1_42 (ec86419_1889_1_163 P)

@[reducible] noncomputable def ec86419_1889_1_175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_172

@[reducible] noncomputable def ec86419_1889_1_181 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec86419_1889_1_53 ec86419_1889_1_165

@[reducible] noncomputable def ec86419_1889_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_175

@[reducible] noncomputable def ec86419_1889_1_190 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_170 P ec86419_1889_1_94

@[reducible] noncomputable def ec86419_1889_1_192 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_170 P ec86419_1889_1_93

@[reducible] noncomputable def ec86419_1889_1_197 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_170 P ec86419_1889_1_95

@[reducible] noncomputable def ec86419_1889_1_198 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_169 P ec86419_1889_1_94

@[reducible] noncomputable def ec86419_1889_1_201 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_47 (ec86419_1889_1_146 P) ec86419_1889_1_119

@[reducible] noncomputable def ec86419_1889_1_207 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_100 (ec86419_1889_1_106 (ec86419_1889_1_113 P) ec86419_1889_1_90)

@[reducible] noncomputable def ec86419_1889_1_217 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_68 ec86419_1889_1_116 (ec86419_1889_1_158 P)

@[reducible] noncomputable def ec86419_1889_1_225 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_69 ec86419_1889_1_34 (ec86419_1889_1_201 P)

@[reducible] noncomputable def ec86419_1889_1_228 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_207 P ec86419_1889_1_95

@[reducible] noncomputable def ec86419_1889_1_229 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_207 P ec86419_1889_1_94

@[reducible] noncomputable def ec86419_1889_1_230 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_207 P ec86419_1889_1_93

@[reducible] noncomputable def ec86419_1889_1_240 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_99 (ec86419_1889_1_197 P) ec86419_1889_1_91

@[reducible] noncomputable def ec86419_1889_1_241 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_99 (ec86419_1889_1_192 P) ec86419_1889_1_91

@[reducible] noncomputable def ec86419_1889_1_242 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_99 (ec86419_1889_1_198 P) ec86419_1889_1_91

@[reducible] noncomputable def ec86419_1889_1_243 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_99 (ec86419_1889_1_190 P) ec86419_1889_1_91

@[reducible] noncomputable def ec86419_1889_1_254 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_80 ec86419_1889_1_35 (ec86419_1889_1_225 P)

@[reducible] noncomputable def ec86419_1889_1_268 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_99 (ec86419_1889_1_229 P) ec86419_1889_1_91

@[reducible] noncomputable def ec86419_1889_1_271 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_170 P (ec86419_1889_1_228 P)

@[reducible] noncomputable def ec86419_1889_1_272 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_170 P (ec86419_1889_1_230 P)

@[reducible] noncomputable def ec86419_1889_1_276 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_86) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_86 ec86419_1889_1_122 (ec86419_1889_1_254 P)

@[reducible] noncomputable def ec86419_1889_1_296 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_99 (ec86419_1889_1_272 P) ec86419_1889_1_91

@[reducible] noncomputable def ec86419_1889_1_298 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_99 (ec86419_1889_1_271 P) ec86419_1889_1_91

@[reducible] noncomputable def ec86419_1889_1_311 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_101) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_101 ec86419_1889_1_138 (ec86419_1889_1_276 P)

@[reducible] noncomputable def ec86419_1889_1_323 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_104 (ec86419_1889_1_70 P) (ec86419_1889_1_311 P)

@[reducible] noncomputable def ec86419_1889_1_326 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_107) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_107 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec86419_1889_1_323 P)

@[reducible] noncomputable def ec86419_1889_1_335 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_111) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_111 (ec86419_1889_1_123 P) (ec86419_1889_1_326 P)

@[reducible] noncomputable def ec86419_1889_1_339 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_124 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec86419_1889_1_335 P)

@[reducible] noncomputable def ec86419_1889_1_342 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_129 ec86419_1889_1_38 (ec86419_1889_1_339 P)

@[reducible] noncomputable def ec86419_1889_1_344 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_132) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_132 (ec86419_1889_1_43 P) (ec86419_1889_1_342 P)

@[reducible] noncomputable def ec86419_1889_1_349 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_136) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_136 ec86419_1889_1_32 (ec86419_1889_1_344 P)

@[reducible] noncomputable def ec86419_1889_1_351 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_144) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_144 (ec86419_1889_1_130 P) (ec86419_1889_1_349 P)

@[reducible] noncomputable def ec86419_1889_1_354 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_147) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_147 (ec86419_1889_1_118 P) (ec86419_1889_1_351 P)

@[reducible] noncomputable def ec86419_1889_1_359 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_150) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_150 (ec86419_1889_1_167 P) (ec86419_1889_1_354 P)

@[reducible] noncomputable def ec86419_1889_1_361 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_154) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_154 (ec86419_1889_1_145 P) (ec86419_1889_1_359 P)

@[reducible] noncomputable def ec86419_1889_1_362 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_156) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_156 (ec86419_1889_1_67 P) (ec86419_1889_1_361 P)

@[reducible] noncomputable def ec86419_1889_1_363 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_159) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_159 (ec86419_1889_1_168 P) (ec86419_1889_1_362 P)

@[reducible] noncomputable def ec86419_1889_1_368 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_164) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_164 (ec86419_1889_1_152 P) (ec86419_1889_1_363 P)

@[reducible] noncomputable def ec86419_1889_1_369 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_171) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_171 (ec86419_1889_1_33 P) (ec86419_1889_1_368 P)

@[reducible] noncomputable def ec86419_1889_1_371 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_172) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_172 (ec86419_1889_1_126 P) (ec86419_1889_1_369 P)

@[reducible] noncomputable def ec86419_1889_1_373 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6182055054796583236092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6182055054796583236092) ec86419_1889_1_175) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6182055054796583236092) ec86419_1889_1_175 (ec86419_1889_1_37 P) (ec86419_1889_1_371 P)

@[reducible] noncomputable def ec86419_1889_1_375 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)

@[reducible] noncomputable def ec86419_1889_1_617 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : Nat) ↦ ec86419_1889_1_135 P j

@[reducible] noncomputable def ec86419_1889_1_619 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : Nat) ↦ ec86419_1889_1_135 P j

@[reducible] noncomputable def ec86419_1889_1_620 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : Nat) ↦ ec86419_1889_1_135 P j

@[reducible] noncomputable def ec86419_1889_1_621 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : Nat) ↦ ec86419_1889_1_135 P j

@[reducible] noncomputable def ec86419_1889_1_622 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : Nat) ↦ ec86419_1889_1_621 P j

@[reducible] noncomputable def ec86419_1889_1_623 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : Nat) ↦ ec86419_1889_1_135 P j

@[reducible] noncomputable def ec86419_1889_1_624 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : Nat) ↦ ec86419_1889_1_622 P j

@[reducible] noncomputable def ec86419_1889_1_625 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : Nat) ↦ ec86419_1889_1_135 P j

variable {C : Setup P} {L v : ℝ} {b : Pad C L} {e : ℕ}

@[reducible] noncomputable def ec86419_2359_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 345956943104) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 788566020) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10564680) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 464) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5383294996) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_12 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.costBound P v

@[reducible] noncomputable def ec86419_2359_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7910760) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600584) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_19 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec86419_2359_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 470391973879593566234300) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 788566024) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106119299584) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1881567895518374264937200) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600580) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 774692) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3323024) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3474024) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50753437952) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_59 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec86419_2359_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106119299584) ec86419_2359_1_23

@[reducible] noncomputable def ec86419_2359_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 774692) ec86419_2359_1_33

@[reducible] noncomputable def ec86419_2359_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 345956943104) ec86419_2359_1_1

@[reducible] noncomputable def ec86419_2359_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec86419_2359_1_34

@[reducible] noncomputable def ec86419_2359_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec86419_2359_1_27

@[reducible] noncomputable def ec86419_2359_1_67 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec86419_2359_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec86419_2359_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec86419_2359_1_45

@[reducible] noncomputable def ec86419_2359_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec86419_2359_1_28

@[reducible] noncomputable def ec86419_2359_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600584) ec86419_2359_1_14

@[reducible] noncomputable def ec86419_2359_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3323024) ec86419_2359_1_35

@[reducible] noncomputable def ec86419_2359_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7910760) ec86419_2359_1_13

@[reducible] noncomputable def ec86419_2359_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600580) ec86419_2359_1_30

@[reducible] noncomputable def ec86419_2359_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_4

@[reducible] noncomputable def ec86419_2359_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3474024) ec86419_2359_1_43

@[reducible] noncomputable def ec86419_2359_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec86419_2359_1_8

@[reducible] noncomputable def ec86419_2359_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec86419_2359_1_50

@[reducible] noncomputable def ec86419_2359_1_79 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_24 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

@[reducible] noncomputable def ec86419_2359_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec86419_2359_1_25

@[reducible] noncomputable def ec86419_2359_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec86419_2359_1_45

@[reducible] noncomputable def ec86419_2359_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec86419_2359_1_37

@[reducible] noncomputable def ec86419_2359_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50753437952) ec86419_2359_1_48

@[reducible] noncomputable def ec86419_2359_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1881567895518374264937200) ec86419_2359_1_26

@[reducible] noncomputable def ec86419_2359_1_86 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_19 P)

@[reducible] noncomputable def ec86419_2359_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 788566024) ec86419_2359_1_21

@[reducible] noncomputable def ec86419_2359_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec86419_2359_1_32

@[reducible] noncomputable def ec86419_2359_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_7

@[reducible] noncomputable def ec86419_2359_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 788566020) ec86419_2359_1_2

@[reducible] noncomputable def ec86419_2359_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10564680) ec86419_2359_1_5

@[reducible] noncomputable def ec86419_2359_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec86419_2359_1_42

@[reducible] noncomputable def ec86419_2359_1_94 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_17 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec86419_2359_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 464) ec86419_2359_1_10

@[reducible] noncomputable def ec86419_2359_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec86419_2359_1_49

@[reducible] noncomputable def ec86419_2359_1_97 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec86419_2359_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec86419_2359_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec86419_2359_1_34

@[reducible] noncomputable def ec86419_2359_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5383294996) ec86419_2359_1_11

@[reducible] noncomputable def ec86419_2359_1_100 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_12 P v)

@[reducible] noncomputable def ec86419_2359_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec86419_2359_1_31

@[reducible] noncomputable def ec86419_2359_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 470391973879593566234300) ec86419_2359_1_20

@[reducible] noncomputable def ec86419_2359_1_103 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec86419_2359_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec86419_2359_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) ec86419_2359_1_32

@[reducible] noncomputable def ec86419_2359_1_113 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec86419_2359_1_59 P)

@[reducible] noncomputable def ec86419_2359_1_130 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.ABC.Transport.Expansion.strip (ec86419_2359_1_79 P) v

@[reducible] noncomputable def ec86419_2359_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec86419_2359_1_68

@[reducible] noncomputable def ec86419_2359_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106119299584) ec86419_2359_1_61

@[reducible] noncomputable def ec86419_2359_1_133 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec86419_2359_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec86419_2359_1_65) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec86419_2359_1_65

@[reducible] noncomputable def ec86419_2359_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 464) ec86419_2359_1_95

@[reducible] noncomputable def ec86419_2359_1_135 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_94 P)

@[reducible] noncomputable def ec86419_2359_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec86419_2359_1_101

@[reducible] noncomputable def ec86419_2359_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3323024) ec86419_2359_1_70

@[reducible] noncomputable def ec86419_2359_1_138 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec86419_2359_1_86 P)

@[reducible] noncomputable def ec86419_2359_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 774692) ec86419_2359_1_62

@[reducible] noncomputable def ec86419_2359_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 470391973879593566234300) ec86419_2359_1_102

@[reducible] noncomputable def ec86419_2359_1_144 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 230) (ec86419_2359_1_86 P)

@[reducible] noncomputable def ec86419_2359_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec86419_2359_1_88

@[reducible] noncomputable def ec86419_2359_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec86419_2359_1_81

@[reducible] noncomputable def ec86419_2359_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec86419_2359_1_80

@[reducible] noncomputable def ec86419_2359_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec86419_2359_1_78

@[reducible] noncomputable def ec86419_2359_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec86419_2359_1_93

@[reducible] noncomputable def ec86419_2359_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 788566024) ec86419_2359_1_87

@[reducible] noncomputable def ec86419_2359_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec86419_2359_1_65

@[reducible] noncomputable def ec86419_2359_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 345956943104) ec86419_2359_1_63

@[reducible] noncomputable def ec86419_2359_1_161 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec86419_2359_1_86 P)

@[reducible] noncomputable def ec86419_2359_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_74

@[reducible] noncomputable def ec86419_2359_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50753437952) ec86419_2359_1_83

@[reducible] noncomputable def ec86419_2359_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1881567895518374264937200) ec86419_2359_1_84

@[reducible] noncomputable def ec86419_2359_1_167 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_79 P)

@[reducible] noncomputable def ec86419_2359_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10564680) ec86419_2359_1_91

@[reducible] noncomputable def ec86419_2359_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7910760) ec86419_2359_1_72

@[reducible] noncomputable def ec86419_2359_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600584) ec86419_2359_1_69

@[reducible] noncomputable def ec86419_2359_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3474024) ec86419_2359_1_75

@[reducible] noncomputable def ec86419_2359_1_174 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 220) (ec86419_2359_1_86 P)

@[reducible] noncomputable def ec86419_2359_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_89

@[reducible] noncomputable def ec86419_2359_1_227 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec86419_2359_1_145 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec86419_2359_1_145

@[reducible] noncomputable def ec86419_2359_1_229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10564680) ec86419_2359_1_168

@[reducible] noncomputable def ec86419_2359_1_236 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec86419_2359_1_135 P)

@[reducible] noncomputable def ec86419_2359_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_163

@[reducible] noncomputable def ec86419_2359_1_241 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec86419_2359_1_146 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec86419_2359_1_146

@[reducible] noncomputable def ec86419_2359_1_253 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7910760) ec86419_2359_1_169

@[reducible] noncomputable def ec86419_2359_1_259 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec86419_2359_1_167 P)

@[reducible] noncomputable def ec86419_2359_1_264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_176

@[reducible] noncomputable def ec86419_2359_1_280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1881567895518374264937200) ec86419_2359_1_166

@[reducible] noncomputable def ec86419_2359_1_295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec86419_2359_1_131

@[reducible] noncomputable def ec86419_2359_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 470391973879593566234300) ec86419_2359_1_142

@[reducible] noncomputable def ec86419_2359_1_299 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 464) ec86419_2359_1_134

@[reducible] noncomputable def ec86419_2359_1_307 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec86419_2359_1_158 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec86419_2359_1_158

@[reducible] noncomputable def ec86419_2359_1_310 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (ec86419_2359_1_94 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec86419_2359_1_314 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec86419_2359_1_94 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec86419_2359_1_319 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 824600584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600584) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 824600584) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 824600584))

@[reducible] noncomputable def ec86419_2359_1_322 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232))

@[reducible] noncomputable def ec86419_2359_1_323 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1881567895518374264937200) ec86419_2359_1_280

@[reducible] noncomputable def ec86419_2359_1_326 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_264

@[reducible] noncomputable def ec86419_2359_1_332 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212))

@[reducible] noncomputable def ec86419_2359_1_337 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7910760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7910760) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7910760) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7910760))

@[reducible] noncomputable def ec86419_2359_1_339 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec86419_2359_1_340 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 774692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 774692) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 774692) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 774692))

@[reducible] noncomputable def ec86419_2359_1_341 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec86419_2359_1_344 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108))

@[reducible] noncomputable def ec86419_2359_1_349 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 470391973879593566234300) ec86419_2359_1_298

@[reducible] noncomputable def ec86419_2359_1_351 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9282044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9282044) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9282044))

@[reducible] noncomputable def ec86419_2359_1_352 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106119299584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106119299584) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106119299584) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 106119299584))

@[reducible] noncomputable def ec86419_2359_1_356 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec86419_2359_1_81 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec86419_2359_1_81) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec86419_2359_1_81 ec86419_2359_1_53

@[reducible] noncomputable def ec86419_2359_1_357 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6837164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6837164) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6837164))

@[reducible] noncomputable def ec86419_2359_1_358 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000))

@[reducible] noncomputable def ec86419_2359_1_359 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1881567895518374264937200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1881567895518374264937200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1881567895518374264937200) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1881567895518374264937200))

@[reducible] noncomputable def ec86419_2359_1_368 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 470391973879593566234300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 470391973879593566234300) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 470391973879593566234300) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 470391973879593566234300))

@[reducible] noncomputable def ec86419_2359_1_369 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10564680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10564680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10564680) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10564680))

@[reducible] noncomputable def ec86419_2359_1_370 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec86419_2359_1_379 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 345956943104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 345956943104) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 345956943104) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 345956943104))

@[reducible] noncomputable def ec86419_2359_1_381 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec86419_2359_1_383 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3474024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3474024) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3474024) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3474024))

@[reducible] noncomputable def ec86419_2359_1_388 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024))

@[reducible] noncomputable def ec86419_2359_1_391 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_238

@[reducible] noncomputable def ec86419_2359_1_395 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124))

@[reducible] noncomputable def ec86419_2359_1_397 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50753437952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50753437952) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50753437952) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50753437952))

@[reducible] noncomputable def ec86419_2359_1_401 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec86419_2359_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec86419_2359_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) ec86419_2359_1_88 (ec86419_2359_1_59 P)

@[reducible] noncomputable def ec86419_2359_1_404 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 788566024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 788566024) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 788566024) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 788566024))

@[reducible] noncomputable def ec86419_2359_1_405 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3323024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3323024) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3323024) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3323024))

@[reducible] noncomputable def ec86419_2359_1_407 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 788566020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 788566020) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 788566020) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 788566020))

@[reducible] noncomputable def ec86419_2359_1_410 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5383294996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5383294996) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5383294996) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5383294996))

@[reducible] noncomputable def ec86419_2359_1_411 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 464) ec86419_2359_1_299

@[reducible] noncomputable def ec86419_2359_1_413 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 824600580) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600580) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 824600580) (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 824600580))

@[reducible] noncomputable def ec86419_2359_1_419 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_135 P) ec86419_2359_1_60

@[reducible] noncomputable def ec86419_2359_1_439 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1881567895518374264937200) ec86419_2359_1_323

@[reducible] noncomputable def ec86419_2359_1_440 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 464) ec86419_2359_1_411

@[reducible] noncomputable def ec86419_2359_1_468 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 470391973879593566234300) ec86419_2359_1_349

@[reducible] noncomputable def ec86419_2359_1_472 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_326

@[reducible] noncomputable def ec86419_2359_1_473 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_391

@[reducible] noncomputable def ec86419_2359_1_483 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_288 (ec86419_2359_1_94 P)

@[reducible] noncomputable def ec86419_2359_1_484 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec86419_2359_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec86419_2359_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_133 (ec86419_2359_1_167 P)

@[reducible] noncomputable def ec86419_2359_1_493 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1881567895518374264937200) ec86419_2359_1_439

@[reducible] noncomputable def ec86419_2359_1_510 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_472

@[reducible] noncomputable def ec86419_2359_1_511 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec86419_2359_1_19 P)

@[reducible] noncomputable def ec86419_2359_1_515 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_473

@[reducible] noncomputable def ec86419_2359_1_518 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 464) ec86419_2359_1_440

@[reducible] noncomputable def ec86419_2359_1_522 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec86419_2359_1_8) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec86419_2359_1_8 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec86419_2359_1_310 P)

@[reducible] noncomputable def ec86419_2359_1_526 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_139 (ec86419_2359_1_12 P v) (ec86419_2359_1_130 P v)

@[reducible] noncomputable def ec86419_2359_1_527 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_515

@[reducible] noncomputable def ec86419_2359_1_531 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_510

@[reducible] noncomputable def ec86419_2359_1_552 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_531

@[reducible] noncomputable def ec86419_2359_1_561 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_527

@[reducible] noncomputable def ec86419_2359_1_565 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec86419_2359_1_34) :=
  ec86419_2359_1_97 ec86419_2359_1_58 ec86419_2359_1_395

@[reducible] noncomputable def ec86419_2359_1_566 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec86419_2359_1_45) :=
  ec86419_2359_1_67 ec86419_2359_1_60 ec86419_2359_1_344

@[reducible] noncomputable def ec86419_2359_1_567 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec86419_2359_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec86419_2359_1_31 ec86419_2359_1_54 ec86419_2359_1_322

@[reducible] noncomputable def ec86419_2359_1_568 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_511 P ec86419_2359_1_99

@[reducible] noncomputable def ec86419_2359_1_570 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_511 P ec86419_2359_1_92

@[reducible] noncomputable def ec86419_2359_1_571 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_511 P ec86419_2359_1_76

@[reducible] noncomputable def ec86419_2359_1_573 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec86419_2359_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec86419_2359_1_28 ec86419_2359_1_58 ec86419_2359_1_358

@[reducible] noncomputable def ec86419_2359_1_578 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec86419_2359_1_34) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_97 (ec86419_2359_1_86 P) ec86419_2359_1_395

@[reducible] noncomputable def ec86419_2359_1_579 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_561

@[reducible] noncomputable def ec86419_2359_1_580 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_552

@[reducible] noncomputable def ec86419_2359_1_587 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3323024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3323024) ec86419_2359_1_35) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3323024) ec86419_2359_1_35 (ec86419_2359_1_86 P) ec86419_2359_1_405

@[reducible] noncomputable def ec86419_2359_1_588 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3474024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3474024) ec86419_2359_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3474024) ec86419_2359_1_43 (ec86419_2359_1_86 P) ec86419_2359_1_383

@[reducible] noncomputable def ec86419_2359_1_590 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_483 P ec86419_2359_1_209

@[reducible] noncomputable def ec86419_2359_1_591 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_570 P)

@[reducible] noncomputable def ec86419_2359_1_595 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_568 P)

@[reducible] noncomputable def ec86419_2359_1_596 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_571 P)

@[reducible] noncomputable def ec86419_2359_1_599 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_17 (ec86419_2359_1_570 P)

@[reducible] noncomputable def ec86419_2359_1_605 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec86419_2359_1_590 P)

@[reducible] noncomputable def ec86419_2359_1_606 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_17 (ec86419_2359_1_568 P)

@[reducible] noncomputable def ec86419_2359_1_609 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_140 (ec86419_2359_1_94 P) ec86419_2359_1_324

@[reducible] noncomputable def ec86419_2359_1_615 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_580

@[reducible] noncomputable def ec86419_2359_1_617 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_579

@[reducible] noncomputable def ec86419_2359_1_618 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec86419_2359_1_32) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_103 (ec86419_2359_1_135 P) ec86419_2359_1_332

@[reducible] noncomputable def ec86419_2359_1_621 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10564680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10564680) ec86419_2359_1_5) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10564680) ec86419_2359_1_5 (ec86419_2359_1_135 P) ec86419_2359_1_369

@[reducible] noncomputable def ec86419_2359_1_623 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec86419_2359_1_591 P)

@[reducible] noncomputable def ec86419_2359_1_625 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec86419_2359_1_596 P)

@[reducible] noncomputable def ec86419_2359_1_626 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_2359_1_599 P)

@[reducible] noncomputable def ec86419_2359_1_627 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec86419_2359_1_595 P)

@[reducible] noncomputable def ec86419_2359_1_628 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec86419_2359_1_599 P)

@[reducible] noncomputable def ec86419_2359_1_629 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_2359_1_609 P)

@[reducible] noncomputable def ec86419_2359_1_630 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_2359_1_606 P)

@[reducible] noncomputable def ec86419_2359_1_632 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec86419_2359_1_606 P)

@[reducible] noncomputable def ec86419_2359_1_633 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7910760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7910760) ec86419_2359_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7910760) ec86419_2359_1_13 ec86419_2359_1_216 ec86419_2359_1_337

@[reducible] noncomputable def ec86419_2359_1_634 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec86419_2359_1_77 (ec86419_2359_1_522 P)

@[reducible] noncomputable def ec86419_2359_1_640 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_609 P)

@[reducible] noncomputable def ec86419_2359_1_641 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec86419_2359_1_605 P)

@[reducible] noncomputable def ec86419_2359_1_646 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_605 P)

@[reducible] noncomputable def ec86419_2359_1_654 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_617

@[reducible] noncomputable def ec86419_2359_1_659 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_615

@[reducible] noncomputable def ec86419_2359_1_662 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec86419_2359_1_609 P)

@[reducible] noncomputable def ec86419_2359_1_668 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_599 P)

@[reducible] noncomputable def ec86419_2359_1_669 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_606 P)

@[reducible] noncomputable def ec86419_2359_1_672 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_628 P)

@[reducible] noncomputable def ec86419_2359_1_673 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_632 P)

@[reducible] noncomputable def ec86419_2359_1_674 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec86419_2359_1_630 P)

@[reducible] noncomputable def ec86419_2359_1_678 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 320) (ec86419_2359_1_640 P)

@[reducible] noncomputable def ec86419_2359_1_679 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_659

@[reducible] noncomputable def ec86419_2359_1_687 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_654

@[reducible] noncomputable def ec86419_2359_1_689 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec86419_2359_1_669 P)

@[reducible] noncomputable def ec86419_2359_1_694 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_139 (ec86419_2359_1_526 P v) (ec86419_2359_1_12 P v)

@[reducible] noncomputable def ec86419_2359_1_716 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_687

@[reducible] noncomputable def ec86419_2359_1_735 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec86419_2359_1_81) :=
  ec86419_2359_1_356 ec86419_2359_1_566

@[reducible] noncomputable def ec86419_2359_1_736 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec86419_2359_1_68) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec86419_2359_1_68 ec86419_2359_1_53 ec86419_2359_1_573

@[reducible] noncomputable def ec86419_2359_1_739 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec86419_2359_1_101) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec86419_2359_1_101 ec86419_2359_1_52 ec86419_2359_1_567

@[reducible] noncomputable def ec86419_2359_1_744 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_716

@[reducible] noncomputable def ec86419_2359_1_761 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10564680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10564680) ec86419_2359_1_91) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10564680) ec86419_2359_1_91 ec86419_2359_1_60 (ec86419_2359_1_621 P)

@[reducible] noncomputable def ec86419_2359_1_766 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec86419_2359_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_401 P (ec86419_2359_1_618 P)

@[reducible] noncomputable def ec86419_2359_1_774 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec86419_2359_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_484 P (ec86419_2359_1_578 P)

@[reducible] noncomputable def ec86419_2359_1_780 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50753437952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50753437952) ec86419_2359_1_48) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50753437952) ec86419_2359_1_48 (ec86419_2359_1_568 P) ec86419_2359_1_397

@[reducible] noncomputable def ec86419_2359_1_782 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106119299584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106119299584) ec86419_2359_1_23) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106119299584) ec86419_2359_1_23 (ec86419_2359_1_570 P) ec86419_2359_1_352

@[reducible] noncomputable def ec86419_2359_1_783 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 788566024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 788566024) ec86419_2359_1_21) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 788566024) ec86419_2359_1_21 (ec86419_2359_1_568 P) ec86419_2359_1_404

@[reducible] noncomputable def ec86419_2359_1_785 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec86419_2359_1_42) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec86419_2359_1_42 ec86419_2359_1_577 ec86419_2359_1_381

@[reducible] noncomputable def ec86419_2359_1_788 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 470391973879593566234300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 470391973879593566234300) ec86419_2359_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 470391973879593566234300) ec86419_2359_1_20 ec86419_2359_1_577 ec86419_2359_1_368

@[reducible] noncomputable def ec86419_2359_1_792 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec86419_2359_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec86419_2359_1_25 ec86419_2359_1_577 ec86419_2359_1_341

@[reducible] noncomputable def ec86419_2359_1_793 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec86419_2359_1_49) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec86419_2359_1_49 ec86419_2359_1_577 ec86419_2359_1_370

@[reducible] noncomputable def ec86419_2359_1_797 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec86419_2359_1_45) :=
  ec86419_2359_1_67 ec86419_2359_1_577 ec86419_2359_1_344

@[reducible] noncomputable def ec86419_2359_1_799 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1881567895518374264937200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1881567895518374264937200) ec86419_2359_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1881567895518374264937200) ec86419_2359_1_26 ec86419_2359_1_577 ec86419_2359_1_359

@[reducible] noncomputable def ec86419_2359_1_800 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec86419_2359_1_27) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec86419_2359_1_27 (ec86419_2359_1_609 P) (ec86419_2359_1_314 P)

@[reducible] noncomputable def ec86419_2359_1_801 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec86419_2359_1_50) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) ec86419_2359_1_50 (ec86419_2359_1_596 P) ec86419_2359_1_388

@[reducible] noncomputable def ec86419_2359_1_803 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec86419_2359_1_32) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_103 (ec86419_2359_1_596 P) ec86419_2359_1_332

@[reducible] noncomputable def ec86419_2359_1_809 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 824600580) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600580) ec86419_2359_1_30) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 824600580) ec86419_2359_1_30 (ec86419_2359_1_599 P) ec86419_2359_1_413

@[reducible] noncomputable def ec86419_2359_1_811 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5383294996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5383294996) ec86419_2359_1_11) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5383294996) ec86419_2359_1_11 (ec86419_2359_1_609 P) ec86419_2359_1_410

@[reducible] noncomputable def ec86419_2359_1_813 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 788566020) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 788566020) ec86419_2359_1_2) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 788566020) ec86419_2359_1_2 (ec86419_2359_1_606 P) ec86419_2359_1_407

@[reducible] noncomputable def ec86419_2359_1_814 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 824600584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600584) ec86419_2359_1_14) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 824600584) ec86419_2359_1_14 (ec86419_2359_1_599 P) ec86419_2359_1_319

@[reducible] noncomputable def ec86419_2359_1_815 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 345956943104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 345956943104) ec86419_2359_1_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 345956943104) ec86419_2359_1_1 (ec86419_2359_1_609 P) ec86419_2359_1_379

@[reducible] noncomputable def ec86419_2359_1_816 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec86419_2359_1_136 ec86419_2359_1_739

@[reducible] noncomputable def ec86419_2359_1_819 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec86419_2359_1_241 ec86419_2359_1_735

@[reducible] noncomputable def ec86419_2359_1_827 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 774692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 774692) ec86419_2359_1_33) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 774692) ec86419_2359_1_33 (ec86419_2359_1_669 P) ec86419_2359_1_340

@[reducible] noncomputable def ec86419_2359_1_833 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6837164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_4) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6837164) ec86419_2359_1_4 (ec86419_2359_1_669 P) ec86419_2359_1_357

@[reducible] noncomputable def ec86419_2359_1_837 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec86419_2359_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec86419_2359_1_37 ec86419_2359_1_656 ec86419_2359_1_339

@[reducible] noncomputable def ec86419_2359_1_843 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9282044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9282044) ec86419_2359_1_7 (ec86419_2359_1_669 P) ec86419_2359_1_351

@[reducible] noncomputable def ec86419_2359_1_850 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec86419_2359_1_34) :=
  ec86419_2359_1_97 ec86419_2359_1_692 ec86419_2359_1_395

@[reducible] noncomputable def ec86419_2359_1_851 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_227 (ec86419_2359_1_766 P)

@[reducible] noncomputable def ec86419_2359_1_861 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec86419_2359_1_131) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec86419_2359_1_131 ec86419_2359_1_54 ec86419_2359_1_736

@[reducible] noncomputable def ec86419_2359_1_866 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_307 (ec86419_2359_1_774 P)

@[reducible] noncomputable def ec86419_2359_1_867 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec86419_2359_1_96 ec86419_2359_1_793

@[reducible] noncomputable def ec86419_2359_1_878 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec86419_2359_1_66 (ec86419_2359_1_800 P)

@[reducible] noncomputable def ec86419_2359_1_889 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 824600580) ec86419_2359_1_73 (ec86419_2359_1_809 P)

@[reducible] noncomputable def ec86419_2359_1_893 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 788566020) ec86419_2359_1_90 (ec86419_2359_1_813 P)

@[reducible] noncomputable def ec86419_2359_1_896 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5383294996) ec86419_2359_1_98 (ec86419_2359_1_811 P)

@[reducible] noncomputable def ec86419_2359_1_912 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec86419_2359_1_93) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec86419_2359_1_93 ec86419_2359_1_53 ec86419_2359_1_785

@[reducible] noncomputable def ec86419_2359_1_913 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec86419_2359_1_81) :=
  ec86419_2359_1_356 ec86419_2359_1_797

@[reducible] noncomputable def ec86419_2359_1_914 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec86419_2359_1_80) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec86419_2359_1_80 ec86419_2359_1_52 ec86419_2359_1_792

@[reducible] noncomputable def ec86419_2359_1_917 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec86419_2359_1_82 ec86419_2359_1_837

@[reducible] noncomputable def ec86419_2359_1_925 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_646 P) ec86419_2359_1_600

@[reducible] noncomputable def ec86419_2359_1_926 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_669 P) ec86419_2359_1_612

@[reducible] noncomputable def ec86419_2359_1_928 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec86419_2359_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_401 P (ec86419_2359_1_803 P)

@[reducible] noncomputable def ec86419_2359_1_930 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3323024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3323024) ec86419_2359_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3323024) ec86419_2359_1_70 (ec86419_2359_1_595 P) (ec86419_2359_1_587 P)

@[reducible] noncomputable def ec86419_2359_1_931 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec86419_2359_1_78) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) ec86419_2359_1_78 (ec86419_2359_1_86 P) (ec86419_2359_1_801 P)

@[reducible] noncomputable def ec86419_2359_1_932 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3474024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3474024) ec86419_2359_1_75) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3474024) ec86419_2359_1_75 (ec86419_2359_1_591 P) (ec86419_2359_1_588 P)

@[reducible] noncomputable def ec86419_2359_1_945 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_139 (ec86419_2359_1_605 P) (ec86419_2359_1_605 P)

@[reducible] noncomputable def ec86419_2359_1_956 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec86419_2359_1_65) :=
  ec86419_2359_1_133 ec86419_2359_1_692 ec86419_2359_1_565

@[reducible] noncomputable def ec86419_2359_1_957 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec86419_2359_1_295 ec86419_2359_1_861

@[reducible] noncomputable def ec86419_2359_1_967 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7910760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7910760) ec86419_2359_1_72) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7910760) ec86419_2359_1_72 (ec86419_2359_1_669 P) ec86419_2359_1_633

@[reducible] noncomputable def ec86419_2359_1_983 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec86419_2359_1_241 ec86419_2359_1_913

@[reducible] noncomputable def ec86419_2359_1_984 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec86419_2359_1_156 ec86419_2359_1_912

@[reducible] noncomputable def ec86419_2359_1_989 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec86419_2359_1_147 ec86419_2359_1_914

@[reducible] noncomputable def ec86419_2359_1_992 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec86419_2359_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_484 P ec86419_2359_1_850

@[reducible] noncomputable def ec86419_2359_1_1003 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_227 (ec86419_2359_1_928 P)

@[reducible] noncomputable def ec86419_2359_1_1008 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3323024) ec86419_2359_1_137 (ec86419_2359_1_930 P)

@[reducible] noncomputable def ec86419_2359_1_1014 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3474024) ec86419_2359_1_172 (ec86419_2359_1_932 P)

@[reducible] noncomputable def ec86419_2359_1_1017 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec86419_2359_1_152 (ec86419_2359_1_931 P)

@[reducible] noncomputable def ec86419_2359_1_1042 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec86419_2359_1_307 ec86419_2359_1_956

@[reducible] noncomputable def ec86419_2359_1_1052 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106119299584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106119299584) ec86419_2359_1_61) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106119299584) ec86419_2359_1_61 (ec86419_2359_1_591 P) (ec86419_2359_1_782 P)

@[reducible] noncomputable def ec86419_2359_1_1055 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50753437952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50753437952) ec86419_2359_1_83) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50753437952) ec86419_2359_1_83 (ec86419_2359_1_595 P) (ec86419_2359_1_780 P)

@[reducible] noncomputable def ec86419_2359_1_1060 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_307 (ec86419_2359_1_992 P)

@[reducible] noncomputable def ec86419_2359_1_1062 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 788566024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 788566024) ec86419_2359_1_87) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 788566024) ec86419_2359_1_87 (ec86419_2359_1_606 P) (ec86419_2359_1_783 P)

@[reducible] noncomputable def ec86419_2359_1_1063 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 824600584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600584) ec86419_2359_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 824600584) ec86419_2359_1_69 (ec86419_2359_1_570 P) (ec86419_2359_1_814 P)

@[reducible] noncomputable def ec86419_2359_1_1070 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10564680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10564680) ec86419_2359_1_168) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10564680) ec86419_2359_1_168 (ec86419_2359_1_640 P) (ec86419_2359_1_761 P)

@[reducible] noncomputable def ec86419_2359_1_1071 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 470391973879593566234300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 470391973879593566234300) ec86419_2359_1_102) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 470391973879593566234300) ec86419_2359_1_102 (ec86419_2359_1_646 P) ec86419_2359_1_788

@[reducible] noncomputable def ec86419_2359_1_1072 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9282044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_89) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9282044) ec86419_2359_1_89 ec86419_2359_1_577 (ec86419_2359_1_843 P)

@[reducible] noncomputable def ec86419_2359_1_1073 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6837164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_74) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6837164) ec86419_2359_1_74 ec86419_2359_1_577 (ec86419_2359_1_833 P)

@[reducible] noncomputable def ec86419_2359_1_1076 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1881567895518374264937200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1881567895518374264937200) ec86419_2359_1_84) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1881567895518374264937200) ec86419_2359_1_84 (ec86419_2359_1_672 P) ec86419_2359_1_799

@[reducible] noncomputable def ec86419_2359_1_1077 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 774692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 774692) ec86419_2359_1_62) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 774692) ec86419_2359_1_62 (ec86419_2359_1_595 P) (ec86419_2359_1_827 P)

@[reducible] noncomputable def ec86419_2359_1_1080 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 345956943104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 345956943104) ec86419_2359_1_63) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 345956943104) ec86419_2359_1_63 (ec86419_2359_1_640 P) (ec86419_2359_1_815 P)

@[reducible] noncomputable def ec86419_2359_1_1086 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50753437952) ec86419_2359_1_165 (ec86419_2359_1_1055 P)

@[reducible] noncomputable def ec86419_2359_1_1092 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106119299584) ec86419_2359_1_132 (ec86419_2359_1_1052 P)

@[reducible] noncomputable def ec86419_2359_1_1093 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 824600584) ec86419_2359_1_171 (ec86419_2359_1_1063 P)

@[reducible] noncomputable def ec86419_2359_1_1103 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 788566024) ec86419_2359_1_157 (ec86419_2359_1_1062 P)

@[reducible] noncomputable def ec86419_2359_1_1124 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 774692) ec86419_2359_1_141 (ec86419_2359_1_1077 P)

@[reducible] noncomputable def ec86419_2359_1_1127 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10564680) ec86419_2359_1_229 (ec86419_2359_1_1070 P)

@[reducible] noncomputable def ec86419_2359_1_1136 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 345956943104) ec86419_2359_1_160 (ec86419_2359_1_1080 P)

@[reducible] noncomputable def ec86419_2359_1_1162 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7910760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7910760) ec86419_2359_1_169) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7910760) ec86419_2359_1_169 ec86419_2359_1_577 (ec86419_2359_1_967 P)

@[reducible] noncomputable def ec86419_2359_1_1163 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_139 (ec86419_2359_1_945 P) (ec86419_2359_1_694 P v)

@[reducible] noncomputable def ec86419_2359_1_1178 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7910760) ec86419_2359_1_253 (ec86419_2359_1_1162 P)

@[reducible] noncomputable def ec86419_2359_1_1195 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6837164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_163) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6837164) ec86419_2359_1_163 (ec86419_2359_1_595 P) (ec86419_2359_1_1073 P)

@[reducible] noncomputable def ec86419_2359_1_1198 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9282044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_176) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9282044) ec86419_2359_1_176 (ec86419_2359_1_595 P) (ec86419_2359_1_1072 P)

@[reducible] noncomputable def ec86419_2359_1_1200 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 470391973879593566234300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 470391973879593566234300) ec86419_2359_1_142) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 470391973879593566234300) ec86419_2359_1_142 (ec86419_2359_1_609 P) (ec86419_2359_1_1071 P)

@[reducible] noncomputable def ec86419_2359_1_1202 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1881567895518374264937200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1881567895518374264937200) ec86419_2359_1_166) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1881567895518374264937200) ec86419_2359_1_166 (ec86419_2359_1_599 P) (ec86419_2359_1_1076 P)

@[reducible] noncomputable def ec86419_2359_1_1226 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6837164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_238) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6837164) ec86419_2359_1_238 (ec86419_2359_1_135 P) (ec86419_2359_1_1195 P)

@[reducible] noncomputable def ec86419_2359_1_1238 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6837164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_391) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6837164) ec86419_2359_1_391 (ec86419_2359_1_59 P) (ec86419_2359_1_1226 P)

@[reducible] noncomputable def ec86419_2359_1_1241 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9282044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_264) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9282044) ec86419_2359_1_264 ec86419_2359_1_692 (ec86419_2359_1_1198 P)

@[reducible] noncomputable def ec86419_2359_1_1242 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 470391973879593566234300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 470391973879593566234300) ec86419_2359_1_298) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 470391973879593566234300) ec86419_2359_1_298 (ec86419_2359_1_673 P) (ec86419_2359_1_1200 P)

@[reducible] noncomputable def ec86419_2359_1_1243 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1881567895518374264937200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1881567895518374264937200) ec86419_2359_1_280) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1881567895518374264937200) ec86419_2359_1_280 (ec86419_2359_1_673 P) (ec86419_2359_1_1202 P)

@[reducible] noncomputable def ec86419_2359_1_1246 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_139 (ec86419_2359_1_1163 P v) (ec86419_2359_1_945 P)

@[reducible] noncomputable def ec86419_2359_1_1250 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 464) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 464) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 464) (nat_lit 1) (ec86419_2359_1_1246 P v) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 464))

@[reducible] noncomputable def ec86419_2359_1_1254 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9282044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_326) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9282044) ec86419_2359_1_326 (ec86419_2359_1_167 P) (ec86419_2359_1_1241 P)

@[reducible] noncomputable def ec86419_2359_1_1268 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 470391973879593566234300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 470391973879593566234300) ec86419_2359_1_349) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 470391973879593566234300) ec86419_2359_1_349 (ec86419_2359_1_606 P) (ec86419_2359_1_1242 P)

@[reducible] noncomputable def ec86419_2359_1_1269 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1881567895518374264937200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1881567895518374264937200) ec86419_2359_1_323) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1881567895518374264937200) ec86419_2359_1_323 (ec86419_2359_1_606 P) (ec86419_2359_1_1243 P)

@[reducible] noncomputable def ec86419_2359_1_1271 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6837164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_473) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6837164) ec86419_2359_1_473 ec86419_2359_1_692 (ec86419_2359_1_1238 P)

@[reducible] noncomputable def ec86419_2359_1_1273 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9282044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_472) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9282044) ec86419_2359_1_472 (ec86419_2359_1_86 P) (ec86419_2359_1_1254 P)

@[reducible] noncomputable def ec86419_2359_1_1275 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 464) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 464) ec86419_2359_1_10) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 464) ec86419_2359_1_10 (ec86419_2359_1_694 P v) (ec86419_2359_1_1250 P v)

@[reducible] noncomputable def ec86419_2359_1_1283 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 470391973879593566234300) ec86419_2359_1_468 (ec86419_2359_1_1268 P)

@[reducible] noncomputable def ec86419_2359_1_1291 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1881567895518374264937200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1881567895518374264937200) ec86419_2359_1_439) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1881567895518374264937200) ec86419_2359_1_439 (ec86419_2359_1_100 P v) (ec86419_2359_1_1269 P)

@[reducible] noncomputable def ec86419_2359_1_1295 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9282044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_510) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9282044) ec86419_2359_1_510 ec86419_2359_1_58 (ec86419_2359_1_1273 P)

@[reducible] noncomputable def ec86419_2359_1_1296 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6837164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_515) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6837164) ec86419_2359_1_515 (ec86419_2359_1_167 P) (ec86419_2359_1_1271 P)

@[reducible] noncomputable def ec86419_2359_1_1297 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 464) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 464) ec86419_2359_1_95) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 464) ec86419_2359_1_95 (ec86419_2359_1_526 P v) (ec86419_2359_1_1275 P v)

@[reducible] noncomputable def ec86419_2359_1_1305 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1881567895518374264937200) ec86419_2359_1_493 (ec86419_2359_1_1291 P v)

@[reducible] noncomputable def ec86419_2359_1_1316 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 464) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 464) ec86419_2359_1_134) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 464) ec86419_2359_1_134 (ec86419_2359_1_12 P v) (ec86419_2359_1_1297 P v)

@[reducible] noncomputable def ec86419_2359_1_1317 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9282044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_531) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9282044) ec86419_2359_1_531 ec86419_2359_1_53 (ec86419_2359_1_1295 P)

@[reducible] noncomputable def ec86419_2359_1_1327 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6837164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_527) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6837164) ec86419_2359_1_527 (ec86419_2359_1_640 P) (ec86419_2359_1_1296 P)

@[reducible] noncomputable def ec86419_2359_1_1328 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9282044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_552) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9282044) ec86419_2359_1_552 ec86419_2359_1_54 (ec86419_2359_1_1317 P)

@[reducible] noncomputable def ec86419_2359_1_1338 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9282044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_580) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9282044) ec86419_2359_1_580 ec86419_2359_1_52 (ec86419_2359_1_1328 P)

@[reducible] noncomputable def ec86419_2359_1_1341 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6837164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_561) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6837164) ec86419_2359_1_561 (ec86419_2359_1_596 P) (ec86419_2359_1_1327 P)

@[reducible] noncomputable def ec86419_2359_1_1346 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6837164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_579) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6837164) ec86419_2359_1_579 (ec86419_2359_1_86 P) (ec86419_2359_1_1341 P)

@[reducible] noncomputable def ec86419_2359_1_1347 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 464) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 464) ec86419_2359_1_299) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 464) ec86419_2359_1_299 (ec86419_2359_1_1163 P v) (ec86419_2359_1_1316 P v)

@[reducible] noncomputable def ec86419_2359_1_1351 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9282044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_615) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9282044) ec86419_2359_1_615 (ec86419_2359_1_668 P) (ec86419_2359_1_1338 P)

@[reducible] noncomputable def ec86419_2359_1_1355 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6837164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_617) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6837164) ec86419_2359_1_617 ec86419_2359_1_58 (ec86419_2359_1_1346 P)

@[reducible] noncomputable def ec86419_2359_1_1360 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9282044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9282044) ec86419_2359_1_659) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9282044) ec86419_2359_1_659 (ec86419_2359_1_591 P) (ec86419_2359_1_1351 P)

@[reducible] noncomputable def ec86419_2359_1_1361 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6837164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_654) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6837164) ec86419_2359_1_654 ec86419_2359_1_60 (ec86419_2359_1_1355 P)

@[reducible] noncomputable def ec86419_2359_1_1362 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 464) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 464) ec86419_2359_1_411) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 464) ec86419_2359_1_411 (ec86419_2359_1_945 P) (ec86419_2359_1_1347 P v)

@[reducible] noncomputable def ec86419_2359_1_1368 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P)

@[reducible] noncomputable def ec86419_2359_1_1379 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 464) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 464) ec86419_2359_1_440) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 464) ec86419_2359_1_440 (ec86419_2359_1_130 P v) (ec86419_2359_1_1362 P v)

@[reducible] noncomputable def ec86419_2359_1_1380 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6837164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_687) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6837164) ec86419_2359_1_687 ec86419_2359_1_53 (ec86419_2359_1_1361 P)

@[reducible] noncomputable def ec86419_2359_1_1384 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6837164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_716) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6837164) ec86419_2359_1_716 ec86419_2359_1_54 (ec86419_2359_1_1380 P)

@[reducible] noncomputable def ec86419_2359_1_1385 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 464) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 464) ec86419_2359_1_518) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 464) ec86419_2359_1_518 (ec86419_2359_1_605 P) (ec86419_2359_1_1379 P v)

@[reducible] noncomputable def ec86419_2359_1_1390 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6837164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6837164) ec86419_2359_1_744) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6837164) ec86419_2359_1_744 ec86419_2359_1_52 (ec86419_2359_1_1384 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


