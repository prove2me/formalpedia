-- Prove2me | Definitions.hex_e2.hex_60.Def_OAIQ844VE541
-- name    : OAIQ844VE541
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T05:19:09.898475+00:00
-- url     : https://prove2.me/theorems/e260aa97-9fd2-5cae-9844-cea7d6e1e75d
-- title:
--   Definitions bundle OAIQ844VE541 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 612 declarations of OpenAI's Lean: 242 definitions and 370 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_110`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3649_1_141` and 202 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CongruenceCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruenceCorrection.lean), [`EffectiveVojta_Obstruction_TransportSchedule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportSchedule.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE528`, `OAIQ844VE529` and `OAIQ844VE530` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE556`, `OAIQ844VE557`, `OAIQ844VE558`, `OAIQ844VE559`, `OAIQ844VE560` and `OAIQ844VE561`.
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
import Definitions.hex_e7.hex_9a.Def_OAIQ844VE528
import Definitions.hex_5b.hex_07.Def_OAIQ844VE529
import Definitions.hex_b6.hex_8f.Def_OAIQ844VE530

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruenceCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec47247_3649_1_9 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_3649_1_2 P).2

omit hL in
@[reducible] noncomputable def ec47247_3649_1_23 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3649_1_21

omit hL in
@[reducible] noncomputable def ec47247_3649_1_25 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3649_1_21

omit hL in
@[reducible] noncomputable def ec47247_3649_1_26 :
    Nat :=
  ec47247_3649_1_25 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_28 :
    Nat :=
  ec47247_3649_1_23 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_33 :
    Nat :=
  ec47247_3649_1_25 ec47247_3649_1_1

omit hL in
@[reducible] noncomputable def ec47247_3649_1_34 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec47247_3649_1_28

omit hL in
@[reducible] noncomputable def ec47247_3649_1_35 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_3649_1_26

omit hL in
@[reducible] noncomputable def ec47247_3649_1_39 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec47247_3649_1_35

omit hL in
@[reducible] noncomputable def ec47247_3649_1_44 :
    Nat :=
  Nat.add ec47247_3649_1_34 ec47247_3649_1_33

omit hL in
theorem ec47247_3649_1_63 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec47247_3649_1_54) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec47247_3649_1_54 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

omit hL in
theorem ec47247_3649_1_66 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_3649_1_64 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_3649_1_64 P))) (ec47247_3649_1_64 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_3649_1_64 P)

omit hL in
theorem ec47247_3649_1_68 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_3649_1_64 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_3649_1_66 P).1

omit hL in
theorem ec47247_3649_1_73 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_3649_1_69 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_3649_1_69 P))) (ec47247_3649_1_69 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_3649_1_69 P)

omit hL in
theorem ec47247_3649_1_78 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3649_1_74 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3649_1_74 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3649_1_74 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3649_1_74 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec47247_3649_1_74 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3649_1_74 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec47247_3649_1_74 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3649_1_74 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3649_1_74 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3649_1_74 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3649_1_74 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3649_1_74 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_3649_1_74 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3649_1_74 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_3649_1_74 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3649_1_74 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3649_1_74 P) → @LE.le.{0} Real Real.instLE (ec47247_3649_1_74 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3649_1_74 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3649_1_74 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3649_1_74 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3649_1_74 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3649_1_74 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3649_1_74 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3649_1_74 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3649_1_74 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec47247_3649_1_74 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3649_1_83

omit hL in
@[reducible] noncomputable def ec47247_3649_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3649_1_83

omit hL in
@[reducible] noncomputable def ec47247_3649_1_87 :
    Nat :=
  ec47247_3649_1_85 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_88 :
    Nat :=
  ec47247_3649_1_84 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_89 :
    Nat :=
  Nat.mul (nat_lit 69) ec47247_3649_1_88

omit hL in
@[reducible] noncomputable def ec47247_3649_1_90 :
    Nat :=
  ec47247_3649_1_85 ec47247_3649_1_8

omit hL in
@[reducible] noncomputable def ec47247_3649_1_91 :
    Nat :=
  ec47247_3649_1_84 ec47247_3649_1_8

omit hL in
@[reducible] noncomputable def ec47247_3649_1_92 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec47247_3649_1_87

omit hL in
@[reducible] noncomputable def ec47247_3649_1_93 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_3649_1_87

omit hL in
@[reducible] noncomputable def ec47247_3649_1_94 :
    Nat :=
  ec47247_3649_1_84 ec47247_3649_1_16

omit hL in
@[reducible] noncomputable def ec47247_3649_1_95 :
    Nat :=
  ec47247_3649_1_85 ec47247_3649_1_16

omit hL in
@[reducible] noncomputable def ec47247_3649_1_96 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_3649_1_91

omit hL in
theorem ec47247_3649_1_98 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_3649_1_21 ec47247_3649_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec47247_3649_1_21 ec47247_3649_1_82) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3649_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec47247_3649_1_21 ec47247_3649_1_82

omit hL in
theorem ec47247_3649_1_99 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_3649_1_21 ec47247_3649_1_82 ec47247_3649_1_21 ec47247_3649_1_82 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec47247_3649_1_21 ec47247_3649_1_82

omit hL in
theorem ec47247_3649_1_100 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_3649_1_21 ec47247_3649_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec47247_3649_1_21 ec47247_3649_1_82) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3649_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec47247_3649_1_21 ec47247_3649_1_82

omit hL in
@[reducible] noncomputable def ec47247_3649_1_101 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 167125955375680)) ec47247_3649_1_93

omit hL in
@[reducible] noncomputable def ec47247_3649_1_102 :
    Nat :=
  ec47247_3649_1_85 ec47247_3649_1_27

omit hL in
@[reducible] noncomputable def ec47247_3649_1_103 :
    Nat :=
  ec47247_3649_1_84 ec47247_3649_1_27

omit hL in
@[reducible] noncomputable def ec47247_3649_1_104 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_3649_1_102

omit hL in
@[reducible] noncomputable def ec47247_3649_1_105 :
    Nat :=
  ec47247_3649_1_84 ec47247_3649_1_32

omit hL in
@[reducible] noncomputable def ec47247_3649_1_106 :
    Nat :=
  Nat.mul (nat_lit 594) ec47247_3649_1_103

omit hL in
@[reducible] noncomputable def ec47247_3649_1_107 :
    Nat :=
  ec47247_3649_1_85 ec47247_3649_1_32

omit hL in
@[reducible] noncomputable def ec47247_3649_1_108 :
    Nat :=
  ec47247_3649_1_85 ec47247_3649_1_38

omit hL in
@[reducible] noncomputable def ec47247_3649_1_109 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_3649_1_107

omit hL in
@[reducible] noncomputable def ec47247_3649_1_110 :
    Nat :=
  ec47247_3649_1_84 ec47247_3649_1_38

omit hL in
@[reducible] noncomputable def ec47247_3649_1_111 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_3649_1_105

omit hL in
@[reducible] noncomputable def ec47247_3649_1_112 :
    Nat :=
  ec47247_3649_1_84 ec47247_3649_1_41

omit hL in
@[reducible] noncomputable def ec47247_3649_1_113 :
    Nat :=
  ec47247_3649_1_85 ec47247_3649_1_41

omit hL in
@[reducible] noncomputable def ec47247_3649_1_114 :
    Nat :=
  ec47247_3649_1_85 ec47247_3649_1_42

omit hL in
@[reducible] noncomputable def ec47247_3649_1_115 :
    Nat :=
  Nat.mul (nat_lit 300) ec47247_3649_1_113

omit hL in
@[reducible] noncomputable def ec47247_3649_1_116 :
    Nat :=
  ec47247_3649_1_84 ec47247_3649_1_42

omit hL in
@[reducible] noncomputable def ec47247_3649_1_117 :
    Nat :=
  Nat.mul (nat_lit 10000) ec47247_3649_1_112

omit hL in
@[reducible] noncomputable def ec47247_3649_1_118 :
    Nat :=
  ec47247_3649_1_84 ec47247_3649_1_43

omit hL in
@[reducible] noncomputable def ec47247_3649_1_119 :
    Nat :=
  ec47247_3649_1_85 ec47247_3649_1_43

omit hL in
@[reducible] noncomputable def ec47247_3649_1_120 :
    Nat :=
  Nat.mul (nat_lit 65536) ec47247_3649_1_116

omit hL in
@[reducible] noncomputable def ec47247_3649_1_121 :
    Nat :=
  ec47247_3649_1_84 ec47247_3649_1_47

omit hL in
@[reducible] noncomputable def ec47247_3649_1_122 :
    Nat :=
  ec47247_3649_1_85 ec47247_3649_1_47

omit hL in
@[reducible] noncomputable def ec47247_3649_1_124 :
    Nat :=
  Nat.mul (nat_lit 300) ec47247_3649_1_118

omit hL in
@[reducible] noncomputable def ec47247_3649_1_125 :
    Nat :=
  ec47247_3649_1_85 ec47247_3649_1_50

omit hL in
@[reducible] noncomputable def ec47247_3649_1_126 :
    Nat :=
  ec47247_3649_1_84 ec47247_3649_1_50

omit hL in
@[reducible] noncomputable def ec47247_3649_1_127 :
    Nat :=
  ec47247_3649_1_85 ec47247_3649_1_57

omit hL in
@[reducible] noncomputable def ec47247_3649_1_128 :
    Nat :=
  ec47247_3649_1_84 ec47247_3649_1_57

omit hL in
@[reducible] noncomputable def ec47247_3649_1_129 :
    Nat :=
  ec47247_3649_1_85 ec47247_3649_1_60

omit hL in
@[reducible] noncomputable def ec47247_3649_1_130 :
    Nat :=
  ec47247_3649_1_84 ec47247_3649_1_60

omit hL in
@[reducible] noncomputable def ec47247_3649_1_131 :
    Nat :=
  ec47247_3649_1_84 ec47247_3649_1_62

omit hL in
@[reducible] noncomputable def ec47247_3649_1_132 :
    Nat :=
  ec47247_3649_1_85 ec47247_3649_1_62

omit hL in
@[reducible] noncomputable def ec47247_3649_1_133 :
    Nat :=
  ec47247_3649_1_85 ec47247_3649_1_65

omit hL in
@[reducible] noncomputable def ec47247_3649_1_134 :
    Nat :=
  ec47247_3649_1_84 ec47247_3649_1_65

omit hL in
@[reducible] noncomputable def ec47247_3649_1_135 :
    Nat :=
  ec47247_3649_1_84 ec47247_3649_1_71

omit hL in
@[reducible] noncomputable def ec47247_3649_1_136 :
    Nat :=
  ec47247_3649_1_85 ec47247_3649_1_71

omit hL in
@[reducible] noncomputable def ec47247_3649_1_137 :
    Nat :=
  Nat.mul (nat_lit 4) ec47247_3649_1_136

omit hL in
@[reducible] noncomputable def ec47247_3649_1_138 :
    Nat :=
  ec47247_3649_1_84 ec47247_3649_1_75

omit hL in
@[reducible] noncomputable def ec47247_3649_1_139 :
    Nat :=
  ec47247_3649_1_85 ec47247_3649_1_75

omit hL in
@[reducible] noncomputable def ec47247_3649_1_141 :
    Nat :=
  ec47247_3649_1_84 ec47247_3649_1_77

omit hL in
@[reducible] noncomputable def ec47247_3649_1_142 :
    Nat :=
  ec47247_3649_1_85 ec47247_3649_1_77

omit hL in
@[reducible] noncomputable def ec47247_3649_1_143 :
    Nat :=
  ec47247_3649_1_84 ec47247_3649_1_79

omit hL in
@[reducible] noncomputable def ec47247_3649_1_144 :
    Nat :=
  ec47247_3649_1_85 ec47247_3649_1_79

omit hL in
@[reducible] noncomputable def ec47247_3649_1_145 :
    Nat :=
  ec47247_3649_1_84 ec47247_3649_1_80

omit hL in
@[reducible] noncomputable def ec47247_3649_1_146 :
    Nat :=
  ec47247_3649_1_85 ec47247_3649_1_80

omit hL in
@[reducible] noncomputable def ec47247_3649_1_147 :
    Nat :=
  Nat.add ec47247_3649_1_96 ec47247_3649_1_94

omit hL in
@[reducible] noncomputable def ec47247_3649_1_148 :
    Nat :=
  Nat.add ec47247_3649_1_103 ec47247_3649_1_90

omit hL in
@[reducible] noncomputable def ec47247_3649_1_149 :
    Nat :=
  Nat.add ec47247_3649_1_89 ec47247_3649_1_104

omit hL in
@[reducible] noncomputable def ec47247_3649_1_150 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 73232547838463)) ec47247_3649_1_148

omit hL in
@[reducible] noncomputable def ec47247_3649_1_151 :
    Nat :=
  Nat.add ec47247_3649_1_108 ec47247_3649_1_92

omit hL in
@[reducible] noncomputable def ec47247_3649_1_152 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2431549439948)) ec47247_3649_1_149

omit hL in
@[reducible] noncomputable def ec47247_3649_1_153 :
    Nat :=
  Nat.add ec47247_3649_1_111 ec47247_3649_1_95

omit hL in
@[reducible] noncomputable def ec47247_3649_1_154 :
    Nat :=
  ec47247_3649_1_7 ec47247_3649_1_153

omit hL in
@[reducible] noncomputable def ec47247_3649_1_155 :
    Nat :=
  Nat.add ec47247_3649_1_106 ec47247_3649_1_109

omit hL in
@[reducible] noncomputable def ec47247_3649_1_156 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 286064639993)) ec47247_3649_1_155

omit hL in
@[reducible] noncomputable def ec47247_3649_1_157 :
    Nat :=
  Nat.add ec47247_3649_1_110 ec47247_3649_1_113

omit hL in
@[reducible] noncomputable def ec47247_3649_1_159 :
    Nat :=
  ec47247_3649_1_5 ec47247_3649_1_157

omit hL in
@[reducible] noncomputable def ec47247_3649_1_160 :
    Nat :=
  Nat.add ec47247_3649_1_124 ec47247_3649_1_114

omit hL in
@[reducible] noncomputable def ec47247_3649_1_161 :
    Nat :=
  Nat.add ec47247_3649_1_117 ec47247_3649_1_125

omit hL in
@[reducible] noncomputable def ec47247_3649_1_162 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 40684748799)) ec47247_3649_1_160

omit hL in
@[reducible] noncomputable def ec47247_3649_1_163 :
    Nat :=
  ec47247_3649_1_6 ec47247_3649_1_161

omit hL in
@[reducible] noncomputable def ec47247_3649_1_164 :
    Nat :=
  Nat.add ec47247_3649_1_126 ec47247_3649_1_122

omit hL in
@[reducible] noncomputable def ec47247_3649_1_166 :
    Nat :=
  ec47247_3649_1_6 ec47247_3649_1_164

omit hL in
@[reducible] noncomputable def ec47247_3649_1_167 :
    Nat :=
  Nat.add ec47247_3649_1_121 ec47247_3649_1_132

omit hL in
@[reducible] noncomputable def ec47247_3649_1_168 :
    Nat :=
  Nat.add ec47247_3649_1_115 ec47247_3649_1_139

omit hL in
@[reducible] noncomputable def ec47247_3649_1_169 :
    Nat :=
  Nat.add ec47247_3649_1_135 ec47247_3649_1_119

omit hL in
@[reducible] noncomputable def ec47247_3649_1_170 :
    Nat :=
  ec47247_3649_1_6 ec47247_3649_1_167

omit hL in
theorem ec47247_3649_1_171 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_3649_1_21 ec47247_3649_1_82 ec47247_3649_1_1 ec47247_3649_1_36 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec47247_3649_1_21 ec47247_3649_1_82 ec47247_3649_1_1 ec47247_3649_1_59 ec47247_3649_1_36 ec47247_3649_1_99

omit hL in
theorem ec47247_3649_1_172 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3649_1_74 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_3649_1_78 P).1 (ec47247_3649_1_73 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_3649_1_67 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec47247_3649_1_68 P) (ec47247_3649_1_9 P))

omit hL in
@[reducible] noncomputable def ec47247_3649_1_173 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12205424639999)) ec47247_3649_1_169

omit hL in
@[reducible] noncomputable def ec47247_3649_1_174 :
    Nat :=
  ec47247_3649_1_6 ec47247_3649_1_168

omit hL in
@[reducible] noncomputable def ec47247_3649_1_175 :
    Nat :=
  Nat.add ec47247_3649_1_130 ec47247_3649_1_131

omit hL in
@[reducible] noncomputable def ec47247_3649_1_176 :
    Nat :=
  Nat.add ec47247_3649_1_138 ec47247_3649_1_129

omit hL in
@[reducible] noncomputable def ec47247_3649_1_177 :
    Nat :=
  Nat.add ec47247_3649_1_128 ec47247_3649_1_144

omit hL in
@[reducible] noncomputable def ec47247_3649_1_178 :
    Nat :=
  ec47247_3649_1_6 ec47247_3649_1_176

omit hL in
@[reducible] noncomputable def ec47247_3649_1_179 :
    Nat :=
  Nat.add ec47247_3649_1_134 ec47247_3649_1_137

omit hL in
@[reducible] noncomputable def ec47247_3649_1_180 :
    Nat :=
  ec47247_3649_1_6 ec47247_3649_1_177

omit hL in
@[reducible] noncomputable def ec47247_3649_1_181 :
    Nat :=
  ec47247_3649_1_6 ec47247_3649_1_179

omit hL in
@[reducible] noncomputable def ec47247_3649_1_182 :
    Nat :=
  Nat.add ec47247_3649_1_141 ec47247_3649_1_136

omit hL in
@[reducible] noncomputable def ec47247_3649_1_183 :
    Nat :=
  Nat.add ec47247_3649_1_143 ec47247_3649_1_133

omit hL in
@[reducible] noncomputable def ec47247_3649_1_184 :
    Nat :=
  ec47247_3649_1_6 ec47247_3649_1_183

omit hL in
@[reducible] noncomputable def ec47247_3649_1_185 :
    Nat :=
  ec47247_3649_1_7 ec47247_3649_1_182

omit hL in
@[reducible] noncomputable def ec47247_3649_1_186 :
    Nat :=
  Nat.add ec47247_3649_1_145 ec47247_3649_1_142

omit hL in
@[reducible] noncomputable def ec47247_3649_1_187 :
    Nat :=
  Nat.add ec47247_3649_1_120 ec47247_3649_1_151

omit hL in
@[reducible] noncomputable def ec47247_3649_1_188 :
    Nat :=
  ec47247_3649_1_5 ec47247_3649_1_187

omit hL in
@[reducible] noncomputable def ec47247_3649_1_189 :
    Nat :=
  ec47247_3649_1_7 ec47247_3649_1_186

omit hL in
@[reducible] noncomputable def ec47247_3649_1_191 :
    Nat :=
  Nat.add ec47247_3649_1_147 ec47247_3649_1_146

omit hL in
@[reducible] noncomputable def ec47247_3649_1_192 :
    Nat :=
  ec47247_3649_1_7 ec47247_3649_1_191

omit hL in
@[reducible] noncomputable def ec47247_3649_1_194 :
    Nat :=
  Nat.add ec47247_3649_1_175 ec47247_3649_1_127

omit hL in
@[reducible] noncomputable def ec47247_3649_1_195 :
    Nat :=
  Nat.add ec47247_3649_1_184 ec47247_3649_1_101

omit hL in
@[reducible] noncomputable def ec47247_3649_1_196 :
    Nat :=
  ec47247_3649_1_6 ec47247_3649_1_194

omit hL in
@[reducible] noncomputable def ec47247_3649_1_197 :
    Nat :=
  Nat.add ec47247_3649_1_154 ec47247_3649_1_156

omit hL in
@[reducible] noncomputable def ec47247_3649_1_198 :
    Nat :=
  Nat.add ec47247_3649_1_159 ec47247_3649_1_162

omit hL in
@[reducible] noncomputable def ec47247_3649_1_200 :
    Nat :=
  Nat.add ec47247_3649_1_166 ec47247_3649_1_181

omit hL in
@[reducible] noncomputable def ec47247_3649_1_201 :
    Nat :=
  Nat.add ec47247_3649_1_178 ec47247_3649_1_174

omit hL in
@[reducible] noncomputable def ec47247_3649_1_203 :
    Nat :=
  Nat.add ec47247_3649_1_170 ec47247_3649_1_188

omit hL in
@[reducible] noncomputable def ec47247_3649_1_204 :
    Nat :=
  Nat.add ec47247_3649_1_150 ec47247_3649_1_197

omit hL in
@[reducible] noncomputable def ec47247_3649_1_205 :
    Nat :=
  Nat.add ec47247_3649_1_152 ec47247_3649_1_198

omit hL in
@[reducible] noncomputable def ec47247_3649_1_206 :
    Nat :=
  Nat.add ec47247_3649_1_189 ec47247_3649_1_192

omit hL in
@[reducible] noncomputable def ec47247_3649_1_207 :
    Nat :=
  Nat.add ec47247_3649_1_180 ec47247_3649_1_196

omit hL in
@[reducible] noncomputable def ec47247_3649_1_209 :
    Nat :=
  Nat.add ec47247_3649_1_163 ec47247_3649_1_201

omit hL in
@[reducible] noncomputable def ec47247_3649_1_211 :
    Nat :=
  Nat.add ec47247_3649_1_185 ec47247_3649_1_203

omit hL in
@[reducible] noncomputable def ec47247_3649_1_213 :
    Nat :=
  Nat.add ec47247_3649_1_173 ec47247_3649_1_207

omit hL in
@[reducible] noncomputable def ec47247_3649_1_215 :
    Nat :=
  Nat.add ec47247_3649_1_195 ec47247_3649_1_205

omit hL in
@[reducible] noncomputable def ec47247_3649_1_218 :
    Nat :=
  Nat.add ec47247_3649_1_206 ec47247_3649_1_204

omit hL in
@[reducible] noncomputable def ec47247_3649_1_220 :
    Nat :=
  Nat.add ec47247_3649_1_200 ec47247_3649_1_209

omit hL in
theorem ec47247_3649_1_223 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3649_1_83 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)

omit hL in
theorem ec47247_3649_1_224 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)

omit hL in
theorem ec47247_3649_1_225 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2473859040950612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2473859040950612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2473859040950612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3649_1_83 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)

omit hL in
theorem ec47247_3649_1_226 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) ec47247_3649_1_83 (ec47247_3649_1_222 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)

omit hL in
theorem ec47247_3649_1_228 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_3649_1_227 P L)

omit hL in
theorem ec47247_3649_1_229 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_3649_1_227 P L)

omit hL in
theorem ec47247_3649_1_230 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_3649_1_227 P L)

omit hL in
theorem ec47247_3649_1_231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_3649_1_227 P L)

omit hL in
theorem ec47247_3649_1_232 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_3649_1_227 P L)

omit hL in
theorem ec47247_3649_1_233 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_3649_1_227 P L)

omit hL in
theorem ec47247_3649_1_234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_3649_1_227 P L)

omit hL in
theorem ec47247_3649_1_235 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_3649_1_227 P L)

omit hL in
@[reducible] noncomputable def ec47247_3649_1_236 :
    Nat :=
  Nat.add ec47247_3649_1_211 ec47247_3649_1_213

omit hL in
@[reducible] noncomputable def ec47247_3649_1_237 :
    Nat :=
  Nat.add ec47247_3649_1_215 ec47247_3649_1_220

omit hL in
theorem ec47247_3649_1_238 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3649_1_59 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec47247_3649_1_21 ec47247_3649_1_82 (Nat.add ec47247_3649_1_39 ec47247_3649_1_44) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3649_1_59 (nat_lit 0) (ec47247_3649_1_23 ec47247_3649_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec47247_3649_1_97) (ec47247_3649_1_100 ec47247_3649_1_1 ec47247_3649_1_59 ec47247_3649_1_36 ec47247_3649_1_99) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_3649_1_97 ec47247_3649_1_39 ec47247_3649_1_44 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_3649_1_97 ec47247_3649_1_35 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_3649_1_97 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3649_1_22 (nat_lit 0) ec47247_3649_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec47247_3649_1_97) (ec47247_3649_1_98 (nat_lit 1) ec47247_3649_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec47247_3649_1_171) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_3649_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec47247_3649_1_22) ec47247_3649_1_59 ec47247_3649_1_34 ec47247_3649_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_3649_1_97 ec47247_3649_1_22 ec47247_3649_1_28 (nat_lit 1000000) (ec47247_3649_1_100 (nat_lit 1) ec47247_3649_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec47247_3649_1_171)) (ec47247_3649_1_98 ec47247_3649_1_1 ec47247_3649_1_59 ec47247_3649_1_36 ec47247_3649_1_99) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec47247_3649_1_59 ec47247_3649_1_22 Bool.false (nat_lit 1000000) (nat_lit 0) ec47247_3649_1_56)))

omit hL in
@[reducible] noncomputable def ec47247_3649_1_239 :
    Nat :=
  Nat.add ec47247_3649_1_218 ec47247_3649_1_236

omit hL in
theorem ec47247_3649_1_240 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) ec47247_3649_1_80 (ec47247_3649_1_221 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_224 P L ec47247_3649_1_80 ec47247_3649_1_15 (ec47247_3649_1_221 P L) (ec47247_3649_1_226 P L)

omit hL in
theorem ec47247_3649_1_241 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) ec47247_3649_1_79 (ec47247_3649_1_219 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_224 P L ec47247_3649_1_79 (ec47247_3649_1_0 L) (ec47247_3649_1_219 P) (ec47247_3649_1_240 P L)

omit hL in
theorem ec47247_3649_1_242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) ec47247_3649_1_77 (ec47247_3649_1_217 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_224 P L ec47247_3649_1_77 ec47247_3649_1_61 (ec47247_3649_1_217 P) (ec47247_3649_1_241 P L)

omit hL in
theorem ec47247_3649_1_243 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) ec47247_3649_1_75 (ec47247_3649_1_216 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_224 P L ec47247_3649_1_75 (ec47247_3649_1_69 P) (ec47247_3649_1_216 P) (ec47247_3649_1_242 P L)

omit hL in
theorem ec47247_3649_1_244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) ec47247_3649_1_71 (ec47247_3649_1_214 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_224 P L ec47247_3649_1_71 (ec47247_3649_1_30 P) (ec47247_3649_1_214 P) (ec47247_3649_1_243 P L)

omit hL in
theorem ec47247_3649_1_245 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (ec47247_3649_1_30 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3649_1_83 ec47247_3649_1_71) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_223 P L ec47247_3649_1_71 (ec47247_3649_1_30 P) (ec47247_3649_1_214 P) (ec47247_3649_1_243 P L)

omit hL in
theorem ec47247_3649_1_246 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) ec47247_3649_1_65 (ec47247_3649_1_212 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_224 P L ec47247_3649_1_65 (ec47247_3649_1_58 P) (ec47247_3649_1_212 P) (ec47247_3649_1_244 P L)

omit hL in
theorem ec47247_3649_1_247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_3649_1_30 P)) ec47247_3649_1_137 → @Eq.{1} Real (ec47247_3649_1_58 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_3649_1_30 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_134 ec47247_3649_1_137) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_3649_1_227 P L) (ec47247_3649_1_58 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_3649_1_30 P)) ec47247_3649_1_134 ec47247_3649_1_137 (ec47247_3649_1_225 P L ec47247_3649_1_65 (ec47247_3649_1_58 P) (ec47247_3649_1_212 P) (ec47247_3649_1_244 P L))

omit hL in
theorem ec47247_3649_1_248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (ec47247_3649_1_14 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3649_1_83 ec47247_3649_1_62) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_223 P L ec47247_3649_1_62 (ec47247_3649_1_14 P) (ec47247_3649_1_210 P) (ec47247_3649_1_246 P L)

omit hL in
theorem ec47247_3649_1_249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) ec47247_3649_1_62 (ec47247_3649_1_210 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_224 P L ec47247_3649_1_62 (ec47247_3649_1_14 P) (ec47247_3649_1_210 P) (ec47247_3649_1_246 P L)

omit hL in
theorem ec47247_3649_1_250 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3649_1_14 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3649_1_83 ec47247_3649_1_62) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_225 P L ec47247_3649_1_62 (ec47247_3649_1_14 P) (ec47247_3649_1_210 P) (ec47247_3649_1_246 P L)

omit hL in
theorem ec47247_3649_1_251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) ec47247_3649_1_192 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_189 ec47247_3649_1_192) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_228 P L ec47247_3649_1_189 ec47247_3649_1_192 Bool.false Bool.false (ec47247_3649_1_233 P L ec47247_3649_1_186 Bool.false (nat_lit 12205424639743) (ec47247_3649_1_235 P L ec47247_3649_1_15 ec47247_3649_1_61 ec47247_3649_1_145 ec47247_3649_1_142 (ec47247_3649_1_225 P L ec47247_3649_1_80 ec47247_3649_1_15 (ec47247_3649_1_221 P L) (ec47247_3649_1_226 P L)) (ec47247_3649_1_223 P L ec47247_3649_1_77 ec47247_3649_1_61 (ec47247_3649_1_217 P) (ec47247_3649_1_241 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec47247_3649_1_59 Bool.false (nat_lit 1000000) (nat_lit 1) ec47247_3649_1_56)))

omit hL in
theorem ec47247_3649_1_252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) ec47247_3649_1_60 (ec47247_3649_1_208 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_224 P L ec47247_3649_1_60 (ec47247_3649_1_76 P) (ec47247_3649_1_208 P) (ec47247_3649_1_249 P L)

omit hL in
theorem ec47247_3649_1_253 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3649_1_76 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3649_1_83 ec47247_3649_1_60) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_225 P L ec47247_3649_1_60 (ec47247_3649_1_76 P) (ec47247_3649_1_208 P) (ec47247_3649_1_249 P L)

omit hL in
theorem ec47247_3649_1_254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (ec47247_3649_1_76 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3649_1_83 ec47247_3649_1_60) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_223 P L ec47247_3649_1_60 (ec47247_3649_1_76 P) (ec47247_3649_1_208 P) (ec47247_3649_1_249 P L)

omit hL in
theorem ec47247_3649_1_255 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3649_1_14 P)) ec47247_3649_1_131 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3649_1_76 P) (ec47247_3649_1_14 P))) (Nat.add ec47247_3649_1_130 ec47247_3649_1_131) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_229 P L (ec47247_3649_1_76 P) (ec47247_3649_1_14 P) ec47247_3649_1_130 ec47247_3649_1_131 (ec47247_3649_1_253 P L)

omit hL in
theorem ec47247_3649_1_256 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) ec47247_3649_1_57 (ec47247_3649_1_202 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_224 P L ec47247_3649_1_57 (ec47247_3649_1_86 P) (ec47247_3649_1_202 P) (ec47247_3649_1_252 P L)

omit hL in
theorem ec47247_3649_1_257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (ec47247_3649_1_86 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3649_1_83 ec47247_3649_1_57) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_223 P L ec47247_3649_1_57 (ec47247_3649_1_86 P) (ec47247_3649_1_202 P) (ec47247_3649_1_252 P L)

omit hL in
theorem ec47247_3649_1_258 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3649_1_86 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3649_1_83 ec47247_3649_1_57) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_225 P L ec47247_3649_1_57 (ec47247_3649_1_86 P) (ec47247_3649_1_202 P) (ec47247_3649_1_252 P L)

omit hL in
theorem ec47247_3649_1_259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (ec47247_3649_1_0 L) ec47247_3649_1_144 → @LE.le.{0} Real Real.instLE (ec47247_3649_1_86 P) (ec47247_3649_1_0 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_128 ec47247_3649_1_144) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_231 P L (ec47247_3649_1_86 P) (ec47247_3649_1_0 L) ec47247_3649_1_128 ec47247_3649_1_144 (ec47247_3649_1_258 P L)

omit hL in
theorem ec47247_3649_1_260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (ec47247_3649_1_64 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3649_1_83 ec47247_3649_1_50) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_223 P L ec47247_3649_1_50 (ec47247_3649_1_64 P) (ec47247_3649_1_199 P) (ec47247_3649_1_256 P L)

omit hL in
theorem ec47247_3649_1_261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) ec47247_3649_1_50 (ec47247_3649_1_199 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_224 P L ec47247_3649_1_50 (ec47247_3649_1_64 P) (ec47247_3649_1_199 P) (ec47247_3649_1_256 P L)

omit hL in
theorem ec47247_3649_1_262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3649_1_64 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3649_1_83 ec47247_3649_1_50) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_225 P L ec47247_3649_1_50 (ec47247_3649_1_64 P) (ec47247_3649_1_199 P) (ec47247_3649_1_256 P L)

omit hL in
theorem ec47247_3649_1_263 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LT.lt.{0} Real Real.instLT (ec47247_3649_1_0 L) (ec47247_3649_1_58 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_143 ec47247_3649_1_133) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_234 P L (ec47247_3649_1_0 L) (ec47247_3649_1_58 P) ec47247_3649_1_143 ec47247_3649_1_133 (ec47247_3649_1_225 P L ec47247_3649_1_79 (ec47247_3649_1_0 L) (ec47247_3649_1_219 P) (ec47247_3649_1_240 P L)) (ec47247_3649_1_223 P L ec47247_3649_1_65 (ec47247_3649_1_58 P) (ec47247_3649_1_212 P) (ec47247_3649_1_244 P L))

omit hL in
theorem ec47247_3649_1_264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE ec47247_3649_1_61 (ec47247_3649_1_30 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_141 ec47247_3649_1_136) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_231 P L ec47247_3649_1_61 (ec47247_3649_1_30 P) ec47247_3649_1_141 ec47247_3649_1_136 (ec47247_3649_1_225 P L ec47247_3649_1_77 ec47247_3649_1_61 (ec47247_3649_1_217 P) (ec47247_3649_1_241 P L)) (ec47247_3649_1_245 P L)

omit hL in
theorem ec47247_3649_1_265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (ec47247_3649_1_72 P) ec47247_3649_1_122 → @Eq.{1} Real (ec47247_3649_1_72 P) (ec47247_3649_1_64 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_126 ec47247_3649_1_122) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_235 P L (ec47247_3649_1_64 P) (ec47247_3649_1_72 P) ec47247_3649_1_126 ec47247_3649_1_122 (ec47247_3649_1_262 P L)

omit hL in
theorem ec47247_3649_1_266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3649_1_72 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3649_1_83 ec47247_3649_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_225 P L ec47247_3649_1_47 (ec47247_3649_1_72 P) (ec47247_3649_1_193 P) (ec47247_3649_1_261 P L)

omit hL in
theorem ec47247_3649_1_267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (ec47247_3649_1_72 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3649_1_83 ec47247_3649_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_223 P L ec47247_3649_1_47 (ec47247_3649_1_72 P) (ec47247_3649_1_193 P) (ec47247_3649_1_261 P L)

omit hL in
theorem ec47247_3649_1_268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) ec47247_3649_1_47 (ec47247_3649_1_193 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_224 P L ec47247_3649_1_47 (ec47247_3649_1_72 P) (ec47247_3649_1_193 P) (ec47247_3649_1_261 P L)

omit hL in
theorem ec47247_3649_1_269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_141 ec47247_3649_1_136) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_264 P L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec47247_3649_1_59 (ec47247_3649_1_17 P) (ec47247_3649_1_63 P) ec47247_3649_1_238)

omit hL in
theorem ec47247_3649_1_270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (ec47247_3649_1_14 P) ec47247_3649_1_132 → @LE.le.{0} Real Real.instLE (ec47247_3649_1_72 P) (ec47247_3649_1_14 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_121 ec47247_3649_1_132) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_231 P L (ec47247_3649_1_72 P) (ec47247_3649_1_14 P) ec47247_3649_1_121 ec47247_3649_1_132 (ec47247_3649_1_266 P L)

omit hL in
theorem ec47247_3649_1_271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (ec47247_3649_1_19 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3649_1_83 ec47247_3649_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_223 P L ec47247_3649_1_43 (ec47247_3649_1_19 P) (ec47247_3649_1_190 P) (ec47247_3649_1_268 P L)

omit hL in
theorem ec47247_3649_1_272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3649_1_19 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3649_1_83 ec47247_3649_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_225 P L ec47247_3649_1_43 (ec47247_3649_1_19 P) (ec47247_3649_1_190 P) (ec47247_3649_1_268 P L)

omit hL in
theorem ec47247_3649_1_273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) ec47247_3649_1_43 (ec47247_3649_1_190 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_224 P L ec47247_3649_1_43 (ec47247_3649_1_19 P) (ec47247_3649_1_190 P) (ec47247_3649_1_268 P L)

omit hL in
theorem ec47247_3649_1_274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.mul (Nat.succ (nat_lit 12205424639743)) ec47247_3649_1_182) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_233 P L ec47247_3649_1_182 Bool.false (nat_lit 12205424639743) (ec47247_3649_1_269 P L)

omit hL in
theorem ec47247_3649_1_275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec47247_3649_1_19 P))) (Nat.mul (nat_lit 300) ec47247_3649_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_230 P L (ec47247_3649_1_19 P) ec47247_3649_1_118 (nat_lit 300) (ec47247_3649_1_272 P L)

omit hL in
theorem ec47247_3649_1_276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (ec47247_3649_1_55 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3649_1_83 ec47247_3649_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_223 P L ec47247_3649_1_42 (ec47247_3649_1_55 P) (ec47247_3649_1_165 P) (ec47247_3649_1_273 P L)

omit hL in
theorem ec47247_3649_1_277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) ec47247_3649_1_42 (ec47247_3649_1_165 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_224 P L ec47247_3649_1_42 (ec47247_3649_1_55 P) (ec47247_3649_1_165 P) (ec47247_3649_1_273 P L)

omit hL in
theorem ec47247_3649_1_278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3649_1_55 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3649_1_83 ec47247_3649_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_225 P L ec47247_3649_1_42 (ec47247_3649_1_55 P) (ec47247_3649_1_165 P) (ec47247_3649_1_273 P L)

omit hL in
theorem ec47247_3649_1_279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (ec47247_3649_1_86 P) (ec47247_3649_1_0 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_128 ec47247_3649_1_144) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_259 P L (ec47247_3649_1_223 P L ec47247_3649_1_79 (ec47247_3649_1_0 L) (ec47247_3649_1_219 P) (ec47247_3649_1_240 P L))

omit hL in
theorem ec47247_3649_1_280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (ec47247_3649_1_55 P) ec47247_3649_1_114 → @Eq.{1} Real (ec47247_3649_1_55 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec47247_3649_1_19 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_124 ec47247_3649_1_114) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_235 P L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec47247_3649_1_19 P)) (ec47247_3649_1_55 P) ec47247_3649_1_124 ec47247_3649_1_114 (ec47247_3649_1_275 P L)

omit hL in
theorem ec47247_3649_1_281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) ec47247_3649_1_203 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_185 ec47247_3649_1_203) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_228 P L ec47247_3649_1_185 ec47247_3649_1_203 Bool.false Bool.true (ec47247_3649_1_274 P L)

omit hL in
theorem ec47247_3649_1_282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_3649_1_55 P))) (Nat.mul (nat_lit 65536) ec47247_3649_1_116) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_230 P L (ec47247_3649_1_55 P) ec47247_3649_1_116 (nat_lit 65536) (ec47247_3649_1_278 P L)

omit hL in
theorem ec47247_3649_1_283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3649_1_83 ec47247_3649_1_41) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_223 P L ec47247_3649_1_41 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_3649_1_158 P) (ec47247_3649_1_277 P L)

omit hL in
theorem ec47247_3649_1_284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3649_1_83 ec47247_3649_1_41) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_225 P L ec47247_3649_1_41 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_3649_1_158 P) (ec47247_3649_1_277 P L)

omit hL in
theorem ec47247_3649_1_285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) ec47247_3649_1_41 (ec47247_3649_1_158 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_224 P L ec47247_3649_1_41 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_3649_1_158 P) (ec47247_3649_1_277 P L)

omit hL in
theorem ec47247_3649_1_286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_128 ec47247_3649_1_144) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3649_1_279 P L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec47247_3649_1_81 P) L hL (ec47247_3649_1_172 P))

omit hL in
theorem ec47247_3649_1_287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 10000) ec47247_3649_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_230 P L (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_3649_1_112 (nat_lit 10000) (ec47247_3649_1_284 P L)

omit hL in
theorem ec47247_3649_1_288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 300) ec47247_3649_1_113) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_232 P L (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_3649_1_113 (nat_lit 300) (ec47247_3649_1_283 P L)

omit hL in
theorem ec47247_3649_1_289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3649_1_48 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3649_1_83 ec47247_3649_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_225 P L ec47247_3649_1_38 (ec47247_3649_1_48 P) ec47247_3649_1_140 (ec47247_3649_1_285 P L)

omit hL in
theorem ec47247_3649_1_290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (ec47247_3649_1_48 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3649_1_83 ec47247_3649_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_223 P L ec47247_3649_1_38 (ec47247_3649_1_48 P) ec47247_3649_1_140 (ec47247_3649_1_285 P L)

omit hL in
theorem ec47247_3649_1_291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) ec47247_3649_1_38 ec47247_3649_1_140 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_224 P L ec47247_3649_1_38 (ec47247_3649_1_48 P) ec47247_3649_1_140 (ec47247_3649_1_285 P L)

omit hL in
theorem ec47247_3649_1_292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3649_1_48 P) ec47247_3649_1_31) ec47247_3649_1_151 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_3649_1_55 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3649_1_48 P) ec47247_3649_1_31) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_120 ec47247_3649_1_151) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_234 P L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_3649_1_55 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3649_1_48 P) ec47247_3649_1_31) ec47247_3649_1_120 ec47247_3649_1_151 (ec47247_3649_1_282 P L)

omit hL in
theorem ec47247_3649_1_293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.mul (Nat.succ (nat_lit 63)) ec47247_3649_1_177) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3649_1_233 P L ec47247_3649_1_177 Bool.false (nat_lit 63) (ec47247_3649_1_286 P L hL)

omit hL in
theorem ec47247_3649_1_294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3649_1_58 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_3649_1_30 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_134 ec47247_3649_1_137) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_247 P L (ec47247_3649_1_232 P L (ec47247_3649_1_30 P) ec47247_3649_1_136 (nat_lit 4) (ec47247_3649_1_245 P L))

omit hL in
theorem ec47247_3649_1_295 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_134 ec47247_3649_1_137) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_294 P L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec47247_3649_1_17 P) ec47247_3649_1_18 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit hL in
theorem ec47247_3649_1_296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3649_1_76 P) (ec47247_3649_1_69 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_138 ec47247_3649_1_129) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_235 P L (ec47247_3649_1_69 P) (ec47247_3649_1_76 P) ec47247_3649_1_138 ec47247_3649_1_129 (ec47247_3649_1_225 P L ec47247_3649_1_75 (ec47247_3649_1_69 P) (ec47247_3649_1_216 P) (ec47247_3649_1_242 P L)) (ec47247_3649_1_254 P L)

omit hL in
theorem ec47247_3649_1_297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_138 ec47247_3649_1_129) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_296 P L (ec47247_3649_1_73 P).2

omit hL in
theorem ec47247_3649_1_298 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3649_1_13 P))) ec47247_3649_1_115 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec47247_3649_1_227 P L) (ec47247_3649_1_13 P) ec47247_3649_1_115 (ec47247_3649_1_288 P L)

omit hL in
theorem ec47247_3649_1_299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3649_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3649_1_83 ec47247_3649_1_32) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_225 P L ec47247_3649_1_32 ec47247_3649_1_12 ec47247_3649_1_123 (ec47247_3649_1_291 P L)

omit hL in
theorem ec47247_3649_1_300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) ec47247_3649_1_32 ec47247_3649_1_123 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_224 P L ec47247_3649_1_32 ec47247_3649_1_12 ec47247_3649_1_123 (ec47247_3649_1_291 P L)

omit hL in
theorem ec47247_3649_1_301 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) ec47247_3649_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3649_1_83 ec47247_3649_1_32) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_223 P L ec47247_3649_1_32 ec47247_3649_1_12 ec47247_3649_1_123 (ec47247_3649_1_291 P L)

omit hL in
theorem ec47247_3649_1_302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (ec47247_3649_1_64 P) ec47247_3649_1_125 → @Eq.{1} Real (ec47247_3649_1_64 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_117 ec47247_3649_1_125) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_235 P L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec47247_3649_1_64 P) ec47247_3649_1_117 ec47247_3649_1_125 (ec47247_3649_1_287 P L)

omit hL in
theorem ec47247_3649_1_303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) ec47247_3649_1_31 ec47247_3649_1_92 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3649_1_48 P) ec47247_3649_1_31) (Nat.add ec47247_3649_1_108 ec47247_3649_1_92) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_3649_1_227 P L) (ec47247_3649_1_48 P) ec47247_3649_1_31 ec47247_3649_1_108 ec47247_3649_1_92 (ec47247_3649_1_290 P L)

omit hL in
theorem ec47247_3649_1_304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_3649_1_113 → @LE.le.{0} Real Real.instLE (ec47247_3649_1_48 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_110 ec47247_3649_1_113) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_231 P L (ec47247_3649_1_48 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_3649_1_110 ec47247_3649_1_113 (ec47247_3649_1_289 P L)

omit hL in
theorem ec47247_3649_1_305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) ec47247_3649_1_196 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_180 ec47247_3649_1_196) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3649_1_228 P L ec47247_3649_1_180 ec47247_3649_1_196 Bool.false Bool.false (ec47247_3649_1_293 P L hL)

omit hL in
theorem ec47247_3649_1_306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.mul (Nat.succ (nat_lit 63)) ec47247_3649_1_179) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_233 P L ec47247_3649_1_179 Bool.false (nat_lit 63) (ec47247_3649_1_295 P L)

omit hL in
theorem ec47247_3649_1_307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.mul (Nat.succ (nat_lit 63)) ec47247_3649_1_176) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_233 P L ec47247_3649_1_176 Bool.false (nat_lit 63) (ec47247_3649_1_297 P L)

omit hL in
theorem ec47247_3649_1_308 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec47247_3649_1_12) (Nat.mul (nat_lit 256) ec47247_3649_1_107) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_232 P L ec47247_3649_1_12 ec47247_3649_1_107 (nat_lit 256) (ec47247_3649_1_301 P L)

omit hL in
theorem ec47247_3649_1_309 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec47247_3649_1_12)) (Nat.mul (nat_lit 6) ec47247_3649_1_105) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_230 P L ec47247_3649_1_12 ec47247_3649_1_105 (nat_lit 6) (ec47247_3649_1_299 P L)

omit hL in
theorem ec47247_3649_1_310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) ec47247_3649_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3649_1_83 ec47247_3649_1_27) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_223 P L ec47247_3649_1_27 ec47247_3649_1_51 ec47247_3649_1_70 (ec47247_3649_1_300 P L)

omit hL in
theorem ec47247_3649_1_311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) ec47247_3649_1_27 ec47247_3649_1_70 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_224 P L ec47247_3649_1_27 ec47247_3649_1_51 ec47247_3649_1_70 (ec47247_3649_1_300 P L)

omit hL in
theorem ec47247_3649_1_312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3649_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3649_1_83 ec47247_3649_1_27) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_225 P L ec47247_3649_1_27 ec47247_3649_1_51 ec47247_3649_1_70 (ec47247_3649_1_300 P L)

omit hL in
theorem ec47247_3649_1_313 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (ec47247_3649_1_69 P) ec47247_3649_1_139 → @Eq.{1} Real (ec47247_3649_1_69 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3649_1_13 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_115 ec47247_3649_1_139) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_235 P L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3649_1_13 P)) (ec47247_3649_1_69 P) ec47247_3649_1_115 ec47247_3649_1_139 (ec47247_3649_1_298 P L)

omit hL in
theorem ec47247_3649_1_314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3649_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3649_1_83 ec47247_3649_1_16) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_225 P L ec47247_3649_1_16 ec47247_3649_1_11 ec47247_3649_1_49 (ec47247_3649_1_311 P L)

omit hL in
theorem ec47247_3649_1_315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) ec47247_3649_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3649_1_83 ec47247_3649_1_16) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_223 P L ec47247_3649_1_16 ec47247_3649_1_11 ec47247_3649_1_49 (ec47247_3649_1_311 P L)

omit hL in
theorem ec47247_3649_1_316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) ec47247_3649_1_16 ec47247_3649_1_49 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_224 P L ec47247_3649_1_16 ec47247_3649_1_11 ec47247_3649_1_49 (ec47247_3649_1_311 P L)

omit hL in
theorem ec47247_3649_1_317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_3649_1_51) (Nat.mul (nat_lit 100) ec47247_3649_1_102) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_232 P L ec47247_3649_1_51 ec47247_3649_1_102 (nat_lit 100) (ec47247_3649_1_310 P L)

omit hL in
theorem ec47247_3649_1_318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec47247_3649_1_51)) (Nat.mul (nat_lit 594) ec47247_3649_1_103) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_230 P L ec47247_3649_1_51 ec47247_3649_1_103 (nat_lit 594) (ec47247_3649_1_312 P L)

omit hL in
theorem ec47247_3649_1_319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) ec47247_3649_1_11 ec47247_3649_1_95 → @Eq.{1} Real ec47247_3649_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec47247_3649_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_111 ec47247_3649_1_95) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_235 P L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec47247_3649_1_12) ec47247_3649_1_11 ec47247_3649_1_111 ec47247_3649_1_95 (ec47247_3649_1_309 P L)

omit hL in
theorem ec47247_3649_1_320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) ec47247_3649_1_10 ec47247_3649_1_90 → @Eq.{1} Real ec47247_3649_1_10 ec47247_3649_1_51 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_103 ec47247_3649_1_90) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_235 P L ec47247_3649_1_51 ec47247_3649_1_10 ec47247_3649_1_103 ec47247_3649_1_90 (ec47247_3649_1_312 P L)

omit hL in
theorem ec47247_3649_1_321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) ec47247_3649_1_174 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_178 ec47247_3649_1_174) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_228 P L ec47247_3649_1_178 ec47247_3649_1_174 Bool.false Bool.false (ec47247_3649_1_307 P L)

omit hL in
theorem ec47247_3649_1_322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) ec47247_3649_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3649_1_83 ec47247_3649_1_8) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_223 P L ec47247_3649_1_8 ec47247_3649_1_10 ec47247_3649_1_37 (ec47247_3649_1_316 P L)

omit hL in
theorem ec47247_3649_1_323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) ec47247_3649_1_8 ec47247_3649_1_37 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_224 P L ec47247_3649_1_8 ec47247_3649_1_10 ec47247_3649_1_37 (ec47247_3649_1_316 P L)

omit hL in
theorem ec47247_3649_1_324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3649_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3649_1_83 ec47247_3649_1_8) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_225 P L ec47247_3649_1_8 ec47247_3649_1_10 ec47247_3649_1_37 (ec47247_3649_1_316 P L)

omit hL in
theorem ec47247_3649_1_325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec47247_3649_1_12) ec47247_3649_1_109 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec47247_3649_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec47247_3649_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_106 ec47247_3649_1_109) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_231 P L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec47247_3649_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec47247_3649_1_12) ec47247_3649_1_106 ec47247_3649_1_109 (ec47247_3649_1_318 P L)

omit hL in
theorem ec47247_3649_1_326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) ec47247_3649_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3649_1_83 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_223 P L (nat_lit 1) ec47247_3649_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2473859040950612)) (ec47247_3649_1_323 P L)

omit hL in
theorem ec47247_3649_1_327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3649_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3649_1_83 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_225 P L (nat_lit 1) ec47247_3649_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2473859040950612)) (ec47247_3649_1_323 P L)

omit hL in
theorem ec47247_3649_1_328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec47247_3649_1_10)) (Nat.mul (nat_lit 6) ec47247_3649_1_91) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_230 P L ec47247_3649_1_10 ec47247_3649_1_91 (nat_lit 6) (ec47247_3649_1_324 P L)

omit hL in
theorem ec47247_3649_1_329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3649_1_76 P) (ec47247_3649_1_14 P))) (Nat.add ec47247_3649_1_130 ec47247_3649_1_131) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_255 P L (ec47247_3649_1_250 P L)

omit hL in
theorem ec47247_3649_1_330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec47247_3649_1_22)) (Nat.mul (nat_lit 69) ec47247_3649_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_230 P L ec47247_3649_1_22 ec47247_3649_1_88 (nat_lit 69) (ec47247_3649_1_327 P L)

omit hL in
theorem ec47247_3649_1_331 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec47247_3649_1_22) (Nat.mul (nat_lit 1048576) ec47247_3649_1_87) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_232 P L ec47247_3649_1_22 ec47247_3649_1_87 (nat_lit 1048576) (ec47247_3649_1_326 P L)

omit hL in
theorem ec47247_3649_1_332 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3649_1_11) ec47247_3649_1_94 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec47247_3649_1_24 ec47247_3649_1_11)) (Nat.add ec47247_3649_1_96 ec47247_3649_1_94) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_229 P L ec47247_3649_1_24 ec47247_3649_1_11 ec47247_3649_1_96 ec47247_3649_1_94 (ec47247_3649_1_328 P L)

omit hL in
theorem ec47247_3649_1_333 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (ec47247_3649_1_86 P) ec47247_3649_1_127 → @Eq.{1} Real (ec47247_3649_1_86 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3649_1_76 P) (ec47247_3649_1_14 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_175 ec47247_3649_1_127) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_235 P L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3649_1_76 P) (ec47247_3649_1_14 P)) (ec47247_3649_1_86 P) ec47247_3649_1_175 ec47247_3649_1_127 (ec47247_3649_1_329 P L)

omit hL in
theorem ec47247_3649_1_334 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3649_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add (nat_lit 0) ec47247_3649_1_87) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_234 P L OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3649_1_22 (nat_lit 0) ec47247_3649_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_3649_1_227 P L)) (ec47247_3649_1_326 P L)

omit hL in
theorem ec47247_3649_1_335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add (nat_lit 0) ec47247_3649_1_87) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_334 P L OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hL in
theorem ec47247_3649_1_336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_3649_1_51) ec47247_3649_1_104 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec47247_3649_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_3649_1_51) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_89 ec47247_3649_1_104) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_234 P L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec47247_3649_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_3649_1_51) ec47247_3649_1_89 ec47247_3649_1_104 (ec47247_3649_1_330 P L)

omit hL in
theorem ec47247_3649_1_337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (ec47247_3649_1_30 P) (ec47247_3649_1_19 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_135 ec47247_3649_1_119) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_231 P L (ec47247_3649_1_30 P) (ec47247_3649_1_19 P) ec47247_3649_1_135 ec47247_3649_1_119 (ec47247_3649_1_225 P L ec47247_3649_1_71 (ec47247_3649_1_30 P) (ec47247_3649_1_214 P) (ec47247_3649_1_243 P L)) (ec47247_3649_1_271 P L)

omit hL in
theorem ec47247_3649_1_338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.mul (Nat.succ (nat_lit 167125955375680)) ec47247_3649_1_93) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_233 P L ec47247_3649_1_93 Bool.true (nat_lit 167125955375680) (ec47247_3649_1_335 P L)

omit hL in
theorem ec47247_3649_1_339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_135 ec47247_3649_1_119) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_337 P L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec47247_3649_1_17 P) (ec47247_3649_1_3 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3649_1_59 (ec47247_3649_1_17 P) ec47247_3649_1_238 (ec47247_3649_1_63 P)))

omit hL in
theorem ec47247_3649_1_340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (ec47247_3649_1_72 P) (ec47247_3649_1_14 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_121 ec47247_3649_1_132) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_270 P L (ec47247_3649_1_248 P L)

omit hL in
theorem ec47247_3649_1_341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_121 ec47247_3649_1_132) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_340 P L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec47247_3649_1_67 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec47247_3649_1_9 P) (ec47247_3649_1_68 P))

omit hL in
theorem ec47247_3649_1_342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3649_1_69 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3649_1_13 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_115 ec47247_3649_1_139) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_313 P L (ec47247_3649_1_223 P L ec47247_3649_1_75 (ec47247_3649_1_69 P) (ec47247_3649_1_216 P) (ec47247_3649_1_242 P L))

omit hL in
theorem ec47247_3649_1_343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.mul (Nat.succ (nat_lit 12205424639999)) ec47247_3649_1_169) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_233 P L ec47247_3649_1_169 Bool.false (nat_lit 12205424639999) (ec47247_3649_1_339 P L)

omit hL in
theorem ec47247_3649_1_344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_115 ec47247_3649_1_139) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_342 P L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec47247_3649_1_69 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 300) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec47247_3649_1_52 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 300) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec47247_3649_1_45 Bool.false (nat_lit 300) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 300)))))

omit hL in
theorem ec47247_3649_1_345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.mul (Nat.succ (nat_lit 63)) ec47247_3649_1_167) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_233 P L ec47247_3649_1_167 Bool.false (nat_lit 63) (ec47247_3649_1_341 P L)

omit hL in
theorem ec47247_3649_1_346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.mul (Nat.succ (nat_lit 63)) ec47247_3649_1_168) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_233 P L ec47247_3649_1_168 Bool.false (nat_lit 63) (ec47247_3649_1_344 P L)

omit hL in
theorem ec47247_3649_1_347 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) ec47247_3649_1_207 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_173 ec47247_3649_1_207) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_228 P L ec47247_3649_1_173 ec47247_3649_1_207 Bool.false Bool.false (ec47247_3649_1_343 P L)

omit hL in
theorem ec47247_3649_1_348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) ec47247_3649_1_188 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_170 ec47247_3649_1_188) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_228 P L ec47247_3649_1_170 ec47247_3649_1_188 Bool.false Bool.true (ec47247_3649_1_345 P L)

omit hL in
theorem ec47247_3649_1_349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3649_1_72 P) (ec47247_3649_1_64 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_126 ec47247_3649_1_122) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_265 P L (ec47247_3649_1_267 P L)

omit hL in
theorem ec47247_3649_1_350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_126 ec47247_3649_1_122) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_349 P L (ec47247_3649_1_66 P).2

omit hL in
theorem ec47247_3649_1_351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.mul (Nat.succ (nat_lit 63)) ec47247_3649_1_164) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_233 P L ec47247_3649_1_164 Bool.false (nat_lit 63) (ec47247_3649_1_350 P L)

omit hL in
theorem ec47247_3649_1_352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) ec47247_3649_1_181 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_166 ec47247_3649_1_181) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_228 P L ec47247_3649_1_166 ec47247_3649_1_181 Bool.false Bool.false (ec47247_3649_1_351 P L)

omit hL in
theorem ec47247_3649_1_353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3649_1_64 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_117 ec47247_3649_1_125) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_302 P L (ec47247_3649_1_260 P L)

omit hL in
theorem ec47247_3649_1_354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_117 ec47247_3649_1_125) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_353 P L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec47247_3649_1_64 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec47247_3649_1_46 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000))))

omit hL in
theorem ec47247_3649_1_355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.mul (Nat.succ (nat_lit 63)) ec47247_3649_1_161) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_233 P L ec47247_3649_1_161 Bool.false (nat_lit 63) (ec47247_3649_1_354 P L)

omit hL in
theorem ec47247_3649_1_356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3649_1_55 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec47247_3649_1_19 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_124 ec47247_3649_1_114) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_280 P L (ec47247_3649_1_276 P L)

omit hL in
theorem ec47247_3649_1_357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_124 ec47247_3649_1_114) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_356 P L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec47247_3649_1_3 P) ec47247_3649_1_20 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit hL in
theorem ec47247_3649_1_358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.mul (Nat.succ (nat_lit 40684748799)) ec47247_3649_1_160) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_233 P L ec47247_3649_1_160 Bool.false (nat_lit 40684748799) (ec47247_3649_1_357 P L)

omit hL in
theorem ec47247_3649_1_359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) ec47247_3649_1_201 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_163 ec47247_3649_1_201) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_228 P L ec47247_3649_1_163 ec47247_3649_1_201 Bool.false Bool.false (ec47247_3649_1_355 P L)

omit hL in
theorem ec47247_3649_1_360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3649_1_86 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3649_1_76 P) (ec47247_3649_1_14 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_175 ec47247_3649_1_127) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_333 P L (ec47247_3649_1_257 P L)

omit hL in
theorem ec47247_3649_1_361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_175 ec47247_3649_1_127) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_360 P L ((ec47247_3649_1_78 P).2.2.2.2.2.2.2.2.2.2.1 (ec47247_3649_1_172 P))

omit hL in
theorem ec47247_3649_1_362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (ec47247_3649_1_48 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_110 ec47247_3649_1_113) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_304 P L (ec47247_3649_1_283 P L)

omit hL in
theorem ec47247_3649_1_363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_110 ec47247_3649_1_113) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_362 P L (ec47247_3649_1_2 P).1

omit hL in
theorem ec47247_3649_1_364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.mul (Nat.succ (nat_lit 63)) ec47247_3649_1_194) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_233 P L ec47247_3649_1_194 Bool.false (nat_lit 63) (ec47247_3649_1_361 P L)

omit hL in
theorem ec47247_3649_1_365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.mul (Nat.succ (nat_lit 620799)) ec47247_3649_1_157) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_233 P L ec47247_3649_1_157 Bool.false (nat_lit 620799) (ec47247_3649_1_363 P L)

omit hL in
theorem ec47247_3649_1_366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) ec47247_3649_1_162 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_159 ec47247_3649_1_162) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_228 P L ec47247_3649_1_159 ec47247_3649_1_162 Bool.false Bool.false (ec47247_3649_1_365 P L)

omit hL in
theorem ec47247_3649_1_367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real ec47247_3649_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec47247_3649_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_111 ec47247_3649_1_95) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_319 P L (ec47247_3649_1_315 P L)

omit hL in
theorem ec47247_3649_1_368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_111 ec47247_3649_1_95) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_367 P L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

omit hL in
theorem ec47247_3649_1_369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec47247_3649_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec47247_3649_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_106 ec47247_3649_1_109) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_325 P L (ec47247_3649_1_308 P L)

omit hL in
theorem ec47247_3649_1_370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_106 ec47247_3649_1_109) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_369 P L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit hL in
theorem ec47247_3649_1_371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3649_1_48 P) ec47247_3649_1_31) (Nat.add ec47247_3649_1_108 ec47247_3649_1_92) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_303 P L (ec47247_3649_1_331 P L)

omit hL in
theorem ec47247_3649_1_372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real ec47247_3649_1_10 ec47247_3649_1_51 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_103 ec47247_3649_1_90) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_320 P L (ec47247_3649_1_322 P L)

omit hL in
theorem ec47247_3649_1_373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_103 ec47247_3649_1_90) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_372 P L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit hL in
theorem ec47247_3649_1_374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.mul (Nat.succ (nat_lit 12205424639743)) ec47247_3649_1_153) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_233 P L ec47247_3649_1_153 Bool.false (nat_lit 12205424639743) (ec47247_3649_1_368 P L)

omit hL in
theorem ec47247_3649_1_375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.mul (Nat.succ (nat_lit 286064639993)) ec47247_3649_1_155) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_233 P L ec47247_3649_1_155 Bool.false (nat_lit 286064639993) (ec47247_3649_1_370 P L)

omit hL in
theorem ec47247_3649_1_376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.mul (Nat.succ (nat_lit 73232547838463)) ec47247_3649_1_148) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_233 P L ec47247_3649_1_148 Bool.false (nat_lit 73232547838463) (ec47247_3649_1_373 P L)

omit hL in
theorem ec47247_3649_1_377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) ec47247_3649_1_156 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_154 ec47247_3649_1_156) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_228 P L ec47247_3649_1_154 ec47247_3649_1_156 Bool.false Bool.false (ec47247_3649_1_374 P L)

omit hL in
theorem ec47247_3649_1_378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec47247_3649_1_24 ec47247_3649_1_11)) (Nat.add ec47247_3649_1_96 ec47247_3649_1_94) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_332 P L (ec47247_3649_1_314 P L)

omit hL in
theorem ec47247_3649_1_379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) ec47247_3649_1_197 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_150 ec47247_3649_1_197) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_228 P L ec47247_3649_1_150 ec47247_3649_1_197 Bool.false Bool.false (ec47247_3649_1_376 P L)

omit hL in
theorem ec47247_3649_1_380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec47247_3649_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_3649_1_51) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_89 ec47247_3649_1_104) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_336 P L (ec47247_3649_1_317 P L)

omit hL in
theorem ec47247_3649_1_381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_89 ec47247_3649_1_104) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_380 P L OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit hL in
theorem ec47247_3649_1_382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3649_1_227 P L) ec47247_3649_1_15 ec47247_3649_1_146 → @Eq.{1} Real ec47247_3649_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec47247_3649_1_24 ec47247_3649_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_147 ec47247_3649_1_146) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_235 P L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec47247_3649_1_24 ec47247_3649_1_11) ec47247_3649_1_15 ec47247_3649_1_147 ec47247_3649_1_146 (ec47247_3649_1_378 P L)

omit hL in
theorem ec47247_3649_1_383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.mul (Nat.succ (nat_lit 2431549439948)) ec47247_3649_1_149) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_233 P L ec47247_3649_1_149 Bool.true (nat_lit 2431549439948) (ec47247_3649_1_381 P L)

omit hL in
theorem ec47247_3649_1_384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) ec47247_3649_1_198 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_152 ec47247_3649_1_198) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_228 P L ec47247_3649_1_152 ec47247_3649_1_198 Bool.true Bool.false (ec47247_3649_1_383 P L)

omit hL in
theorem ec47247_3649_1_385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real ec47247_3649_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec47247_3649_1_24 ec47247_3649_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_147 ec47247_3649_1_146) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_382 P L (ec47247_3649_1_223 P L ec47247_3649_1_80 ec47247_3649_1_15 (ec47247_3649_1_221 P L) (ec47247_3649_1_226 P L))

omit hL in
theorem ec47247_3649_1_386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_147 ec47247_3649_1_146) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_385 P L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

omit hL in
theorem ec47247_3649_1_387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.mul (Nat.succ (nat_lit 12205424639743)) ec47247_3649_1_191) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_233 P L ec47247_3649_1_191 Bool.false (nat_lit 12205424639743) (ec47247_3649_1_386 P L)

omit hL in
theorem ec47247_3649_1_388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_178 ec47247_3649_1_174) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_321 P L (ec47247_3649_1_346 P L)

omit hL in
theorem ec47247_3649_1_389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_166 ec47247_3649_1_181) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_352 P L (ec47247_3649_1_306 P L)

omit hL in
theorem ec47247_3649_1_390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) ec47247_3649_1_209 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_200 ec47247_3649_1_209) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_228 P L ec47247_3649_1_200 ec47247_3649_1_209 Bool.false Bool.false (ec47247_3649_1_389 P L)

omit hL in
theorem ec47247_3649_1_391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_180 ec47247_3649_1_196) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3649_1_305 P L hL (ec47247_3649_1_364 P L)

omit hL in
theorem ec47247_3649_1_392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_189 ec47247_3649_1_192) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_251 P L (ec47247_3649_1_387 P L)

omit hL in
theorem ec47247_3649_1_393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) ec47247_3649_1_204 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_206 ec47247_3649_1_204) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_228 P L ec47247_3649_1_206 ec47247_3649_1_204 Bool.false Bool.false (ec47247_3649_1_392 P L)

omit hL in
theorem ec47247_3649_1_394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_3649_1_55 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3649_1_48 P) ec47247_3649_1_31) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_120 ec47247_3649_1_151) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_292 P L (ec47247_3649_1_371 P L)

omit hL in
theorem ec47247_3649_1_395 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_120 ec47247_3649_1_151) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_394 P L ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec47247_3649_1_48 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec47247_3649_1_3 P) ec47247_3649_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1)

omit hL in
theorem ec47247_3649_1_396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.mul (Nat.succ (nat_lit 620799)) ec47247_3649_1_187) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_233 P L ec47247_3649_1_187 Bool.true (nat_lit 620799) (ec47247_3649_1_395 P L)

omit hL in
theorem ec47247_3649_1_397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_159 ec47247_3649_1_162) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_366 P L (ec47247_3649_1_358 P L)

omit hL in
theorem ec47247_3649_1_398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_163 ec47247_3649_1_201) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_359 P L (ec47247_3649_1_388 P L)

omit hL in
theorem ec47247_3649_1_399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_173 ec47247_3649_1_207) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3649_1_347 P L (ec47247_3649_1_391 P L hL)

omit hL in
theorem ec47247_3649_1_400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_154 ec47247_3649_1_156) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_377 P L (ec47247_3649_1_375 P L)

omit hL in
theorem ec47247_3649_1_401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_170 ec47247_3649_1_188) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_348 P L (ec47247_3649_1_396 P L)

omit hL in
theorem ec47247_3649_1_402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_185 ec47247_3649_1_203) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_281 P L (ec47247_3649_1_401 P L)

omit hL in
theorem ec47247_3649_1_403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) ec47247_3649_1_213 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_211 ec47247_3649_1_213) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_228 P L ec47247_3649_1_211 ec47247_3649_1_213 Bool.true Bool.false (ec47247_3649_1_402 P L)

omit hL in
theorem ec47247_3649_1_404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_152 ec47247_3649_1_198) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_384 P L (ec47247_3649_1_397 P L)

omit hL in
theorem ec47247_3649_1_405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_150 ec47247_3649_1_197) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_379 P L (ec47247_3649_1_400 P L)

omit hL in
theorem ec47247_3649_1_406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_200 ec47247_3649_1_209) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_390 P L (ec47247_3649_1_398 P L)

omit hL in
theorem ec47247_3649_1_407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_206 ec47247_3649_1_204) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_393 P L (ec47247_3649_1_405 P L)

omit hL in
theorem ec47247_3649_1_408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) ec47247_3649_1_236 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_218 ec47247_3649_1_236) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_228 P L ec47247_3649_1_218 ec47247_3649_1_236 Bool.false Bool.true (ec47247_3649_1_407 P L)

omit hL in
theorem ec47247_3649_1_409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_211 ec47247_3649_1_213) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3649_1_403 P L (ec47247_3649_1_399 P L hL)

omit hL in
theorem ec47247_3649_1_410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add ec47247_3649_1_218 ec47247_3649_1_236) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) ↦ ec47247_3649_1_408 P L (ec47247_3649_1_409 P L hL)

omit hL in
theorem ec47247_3649_1_411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3649_1_227 P L) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3649_1_228 P L

omit hL in
theorem ec47247_3649_1_412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → Not (@LE.le.{0} Real Real.instLE (ec47247_3649_1_53 P) L) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (h : Not (@LE.le.{0} Real Real.instLE (ec47247_3649_1_53 P) L)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2473859040950612) ec47247_3649_1_83 (ec47247_3649_1_222 P L) (Nat.add ec47247_3649_1_237 ec47247_3649_1_239) (ec47247_3649_1_411 P L ec47247_3649_1_237 ec47247_3649_1_239 Bool.true Bool.true (ec47247_3649_1_411 P L ec47247_3649_1_215 ec47247_3649_1_220 Bool.true Bool.false (ec47247_3649_1_411 P L ec47247_3649_1_195 ec47247_3649_1_205 Bool.true Bool.true (ec47247_3649_1_411 P L ec47247_3649_1_184 ec47247_3649_1_101 Bool.true Bool.true (ec47247_3649_1_233 P L ec47247_3649_1_183 Bool.true (nat_lit 63) (ec47247_3649_1_263 P L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false L (ec47247_3649_1_53 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec47247_3649_1_53 P) L h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_3649_1_81 P) L (ec47247_3649_1_172 P) hL)))) (ec47247_3649_1_338 P L)) (ec47247_3649_1_404 P L)) (ec47247_3649_1_406 P L)) (ec47247_3649_1_410 P L hL)) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma large_p0 : (P.s : ℝ)^4 ≤ L := by
  first
    | exact
        (@Classical.byContradiction (@LE.le Real Real.instLE (ec47247_3649_1_53 P) L) (ec47247_3649_1_412 P L hL))
    | exact
        (NESTED_SKIPPED)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_490 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_479

omit hL in
@[reducible] noncomputable def ec47247_3900_1_679 :
    Nat :=
  ec47247_3900_1_490 ec47247_3900_1_358

omit hL in
theorem ec47247_4351_1_1 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

omit hL in
@[reducible] noncomputable def ec47247_4351_1_19 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4351_1_18

omit hL in
@[reducible] noncomputable def ec47247_4351_1_22 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_4351_1_18

omit hL in
@[reducible] noncomputable def ec47247_4351_1_23 :
    Nat :=
  ec47247_4351_1_22 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_25 :
    Nat :=
  ec47247_4351_1_19 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_30 :
    Nat :=
  ec47247_4351_1_19 ec47247_4351_1_0

omit hL in
@[reducible] noncomputable def ec47247_4351_1_31 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_4351_1_25

omit hL in
@[reducible] noncomputable def ec47247_4351_1_32 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec47247_4351_1_23

omit hL in
@[reducible] noncomputable def ec47247_4351_1_36 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec47247_4351_1_31

omit hL in
@[reducible] noncomputable def ec47247_4351_1_42 :
    Nat :=
  Nat.add ec47247_4351_1_32 ec47247_4351_1_30

omit hL in
theorem ec47247_4351_1_58 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec47247_4351_1_48) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec47247_4351_1_48 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

omit hL in
theorem ec47247_4351_1_64 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_4351_1_63 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_4351_1_63 P))) (ec47247_4351_1_63 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_4351_1_63 P)

omit hL in
theorem ec47247_4351_1_67 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_4351_1_61 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_4351_1_61 P))) (ec47247_4351_1_61 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_4351_1_61 P)

omit hL in
theorem ec47247_4351_1_72 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_4351_1_65 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_65 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_4351_1_65 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_65 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec47247_4351_1_65 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_65 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec47247_4351_1_65 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_65 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_4351_1_65 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_65 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_4351_1_65 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_65 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_4351_1_65 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_65 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_4351_1_65 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_65 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_4351_1_65 P) → @LE.le.{0} Real Real.instLE (ec47247_4351_1_65 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_65 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_65 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_65 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_65 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_4351_1_65 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_65 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_65 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_4351_1_65 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec47247_4351_1_65 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hL in
theorem ec47247_4351_1_73 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_4351_1_66 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_66 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_4351_1_66 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_66 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec47247_4351_1_66 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_66 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec47247_4351_1_66 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_66 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_4351_1_66 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_66 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_4351_1_66 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_66 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_4351_1_66 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_66 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_4351_1_66 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_66 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_4351_1_66 P) → @LE.le.{0} Real Real.instLE (ec47247_4351_1_66 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_66 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_66 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_66 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_66 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_4351_1_66 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_66 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_66 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_4351_1_66 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec47247_4351_1_66 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_76 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4351_1_75

omit hL in
@[reducible] noncomputable def ec47247_4351_1_77 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_4351_1_75

omit hL in
@[reducible] noncomputable def ec47247_4351_1_80 :
    Nat :=
  ec47247_4351_1_76 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_81 :
    Nat :=
  ec47247_4351_1_77 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_84 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec47247_4351_1_80

omit hL in
@[reducible] noncomputable def ec47247_4351_1_85 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_4351_1_80

omit hL in
@[reducible] noncomputable def ec47247_4351_1_86 :
    Nat :=
  ec47247_4351_1_77 ec47247_4351_1_6

omit hL in
@[reducible] noncomputable def ec47247_4351_1_88 :
    Nat :=
  ec47247_4351_1_76 ec47247_4351_1_6

omit hL in
@[reducible] noncomputable def ec47247_4351_1_89 :
    Nat :=
  Nat.mul (nat_lit 69) ec47247_4351_1_81

omit hL in
@[reducible] noncomputable def ec47247_4351_1_90 :
    Nat :=
  ec47247_4351_1_76 ec47247_4351_1_14

omit hL in
@[reducible] noncomputable def ec47247_4351_1_91 :
    Nat :=
  ec47247_4351_1_77 ec47247_4351_1_14

omit hL in
@[reducible] noncomputable def ec47247_4351_1_92 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5384212479)) ec47247_4351_1_85

omit hL in
@[reducible] noncomputable def ec47247_4351_1_93 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_4351_1_90

omit hL in
@[reducible] noncomputable def ec47247_4351_1_94 :
    Nat :=
  ec47247_4351_1_77 ec47247_4351_1_24

omit hL in
@[reducible] noncomputable def ec47247_4351_1_95 :
    Nat :=
  Nat.mul (nat_lit 594) ec47247_4351_1_91

omit hL in
@[reducible] noncomputable def ec47247_4351_1_96 :
    Nat :=
  ec47247_4351_1_76 ec47247_4351_1_24

omit hL in
theorem ec47247_4351_1_97 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_4351_1_18 ec47247_4351_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec47247_4351_1_18 ec47247_4351_1_79) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4351_1_18 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec47247_4351_1_18 ec47247_4351_1_79

omit hL in
theorem ec47247_4351_1_98 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_4351_1_18 ec47247_4351_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec47247_4351_1_18 ec47247_4351_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_4351_1_18 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec47247_4351_1_18 ec47247_4351_1_79

omit hL in
theorem ec47247_4351_1_101 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_4351_1_18 ec47247_4351_1_79 ec47247_4351_1_18 ec47247_4351_1_79 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec47247_4351_1_18 ec47247_4351_1_79

omit hL in
@[reducible] noncomputable def ec47247_4351_1_102 :
    Nat :=
  ec47247_4351_1_77 ec47247_4351_1_29

omit hL in
@[reducible] noncomputable def ec47247_4351_1_103 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_4351_1_94

omit hL in
@[reducible] noncomputable def ec47247_4351_1_104 :
    Nat :=
  ec47247_4351_1_76 ec47247_4351_1_29

omit hL in
@[reducible] noncomputable def ec47247_4351_1_105 :
    Nat :=
  ec47247_4351_1_76 ec47247_4351_1_34

omit hL in
@[reducible] noncomputable def ec47247_4351_1_106 :
    Nat :=
  ec47247_4351_1_77 ec47247_4351_1_34

omit hL in
@[reducible] noncomputable def ec47247_4351_1_107 :
    Nat :=
  ec47247_4351_1_77 ec47247_4351_1_37

omit hL in
@[reducible] noncomputable def ec47247_4351_1_108 :
    Nat :=
  ec47247_4351_1_76 ec47247_4351_1_37

omit hL in
@[reducible] noncomputable def ec47247_4351_1_109 :
    Nat :=
  Nat.mul (nat_lit 360) ec47247_4351_1_108

omit hL in
@[reducible] noncomputable def ec47247_4351_1_110 :
    Nat :=
  ec47247_4351_1_77 ec47247_4351_1_38

omit hL in
@[reducible] noncomputable def ec47247_4351_1_111 :
    Nat :=
  Nat.mul (nat_lit 380) ec47247_4351_1_107

omit hL in
@[reducible] noncomputable def ec47247_4351_1_112 :
    Nat :=
  ec47247_4351_1_76 ec47247_4351_1_38

omit hL in
@[reducible] noncomputable def ec47247_4351_1_113 :
    Nat :=
  ec47247_4351_1_77 ec47247_4351_1_39

omit hL in
@[reducible] noncomputable def ec47247_4351_1_114 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_4351_1_112

omit hL in
@[reducible] noncomputable def ec47247_4351_1_115 :
    Nat :=
  ec47247_4351_1_76 ec47247_4351_1_39

omit hL in
@[reducible] noncomputable def ec47247_4351_1_116 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_4351_1_110

omit hL in
@[reducible] noncomputable def ec47247_4351_1_117 :
    Nat :=
  ec47247_4351_1_77 ec47247_4351_1_40

omit hL in
@[reducible] noncomputable def ec47247_4351_1_118 :
    Nat :=
  Nat.mul (nat_lit 65536) ec47247_4351_1_113

omit hL in
@[reducible] noncomputable def ec47247_4351_1_119 :
    Nat :=
  ec47247_4351_1_76 ec47247_4351_1_40

omit hL in
@[reducible] noncomputable def ec47247_4351_1_120 :
    Nat :=
  ec47247_4351_1_77 ec47247_4351_1_47

omit hL in
@[reducible] noncomputable def ec47247_4351_1_121 :
    Nat :=
  ec47247_4351_1_76 ec47247_4351_1_47

omit hL in
@[reducible] noncomputable def ec47247_4351_1_122 :
    Nat :=
  Nat.mul (nat_lit 300) ec47247_4351_1_117

omit hL in
@[reducible] noncomputable def ec47247_4351_1_124 :
    Nat :=
  ec47247_4351_1_76 ec47247_4351_1_53

omit hL in
@[reducible] noncomputable def ec47247_4351_1_125 :
    Nat :=
  ec47247_4351_1_77 ec47247_4351_1_53

omit hL in
@[reducible] noncomputable def ec47247_4351_1_126 :
    Nat :=
  ec47247_4351_1_76 ec47247_4351_1_55

omit hL in
@[reducible] noncomputable def ec47247_4351_1_127 :
    Nat :=
  ec47247_4351_1_77 ec47247_4351_1_55

omit hL in
theorem ec47247_4351_1_128 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (ec47247_4351_1_59 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_4351_1_59 P)).1 (ec47247_4351_1_1 P).2

omit hL in
@[reducible] noncomputable def ec47247_4351_1_129 :
    Nat :=
  ec47247_4351_1_76 ec47247_4351_1_57

omit hL in
@[reducible] noncomputable def ec47247_4351_1_130 :
    Nat :=
  ec47247_4351_1_77 ec47247_4351_1_57

omit hL in
@[reducible] noncomputable def ec47247_4351_1_131 :
    Nat :=
  ec47247_4351_1_76 ec47247_4351_1_60

omit hL in
@[reducible] noncomputable def ec47247_4351_1_132 :
    Nat :=
  ec47247_4351_1_77 ec47247_4351_1_60

omit hL in
@[reducible] noncomputable def ec47247_4351_1_133 :
    Nat :=
  ec47247_4351_1_76 ec47247_4351_1_62

omit hL in
@[reducible] noncomputable def ec47247_4351_1_134 :
    Nat :=
  ec47247_4351_1_77 ec47247_4351_1_62

omit hL in
@[reducible] noncomputable def ec47247_4351_1_135 :
    Nat :=
  ec47247_4351_1_77 ec47247_4351_1_68

omit hL in
@[reducible] noncomputable def ec47247_4351_1_136 :
    Nat :=
  ec47247_4351_1_76 ec47247_4351_1_68

omit hL in
@[reducible] noncomputable def ec47247_4351_1_137 :
    Nat :=
  ec47247_4351_1_76 ec47247_4351_1_71

omit hL in
@[reducible] noncomputable def ec47247_4351_1_138 :
    Nat :=
  ec47247_4351_1_77 ec47247_4351_1_71

omit hL in
@[reducible] noncomputable def ec47247_4351_1_140 :
    Nat :=
  ec47247_4351_1_77 ec47247_4351_1_74

omit hL in
@[reducible] noncomputable def ec47247_4351_1_141 :
    Nat :=
  ec47247_4351_1_76 ec47247_4351_1_74

omit hL in
@[reducible] noncomputable def ec47247_4351_1_142 :
    Nat :=
  Nat.add ec47247_4351_1_89 ec47247_4351_1_93

omit hL in
@[reducible] noncomputable def ec47247_4351_1_143 :
    Nat :=
  Nat.add ec47247_4351_1_91 ec47247_4351_1_96

omit hL in
@[reducible] noncomputable def ec47247_4351_1_144 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 78335999)) ec47247_4351_1_142

omit hL in
@[reducible] noncomputable def ec47247_4351_1_145 :
    Nat :=
  Nat.add ec47247_4351_1_105 ec47247_4351_1_84

omit hL in
@[reducible] noncomputable def ec47247_4351_1_146 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2359295999)) ec47247_4351_1_143

omit hL in
@[reducible] noncomputable def ec47247_4351_1_147 :
    Nat :=
  Nat.add ec47247_4351_1_103 ec47247_4351_1_102

omit hL in
@[reducible] noncomputable def ec47247_4351_1_148 :
    Nat :=
  Nat.add ec47247_4351_1_106 ec47247_4351_1_108

omit hL in
@[reducible] noncomputable def ec47247_4351_1_149 :
    Nat :=
  Nat.add ec47247_4351_1_95 ec47247_4351_1_114

omit hL in
@[reducible] noncomputable def ec47247_4351_1_150 :
    Nat :=
  Nat.add ec47247_4351_1_116 ec47247_4351_1_104

omit hL in
@[reducible] noncomputable def ec47247_4351_1_151 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9215999)) ec47247_4351_1_149

omit hL in
@[reducible] noncomputable def ec47247_4351_1_152 :
    Nat :=
  ec47247_4351_1_4 ec47247_4351_1_148

omit hL in
@[reducible] noncomputable def ec47247_4351_1_154 :
    Nat :=
  ec47247_4351_1_3 ec47247_4351_1_150

omit hL in
@[reducible] noncomputable def ec47247_4351_1_155 :
    Nat :=
  Nat.add ec47247_4351_1_122 ec47247_4351_1_115

omit hL in
@[reducible] noncomputable def ec47247_4351_1_156 :
    Nat :=
  Nat.add ec47247_4351_1_86 ec47247_4351_1_137

omit hL in
@[reducible] noncomputable def ec47247_4351_1_157 :
    Nat :=
  ec47247_4351_1_3 ec47247_4351_1_156

omit hL in
@[reducible] noncomputable def ec47247_4351_1_158 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1310719)) ec47247_4351_1_155

omit hL in
@[reducible] noncomputable def ec47247_4351_1_160 :
    Nat :=
  Nat.add ec47247_4351_1_109 ec47247_4351_1_133

omit hL in
@[reducible] noncomputable def ec47247_4351_1_161 :
    Nat :=
  Nat.add ec47247_4351_1_125 ec47247_4351_1_127

omit hL in
@[reducible] noncomputable def ec47247_4351_1_162 :
    Nat :=
  Nat.add ec47247_4351_1_120 ec47247_4351_1_129

omit hL in
@[reducible] noncomputable def ec47247_4351_1_163 :
    Nat :=
  Nat.add ec47247_4351_1_135 ec47247_4351_1_111

omit hL in
theorem ec47247_4351_1_164 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4351_1_66 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_4351_1_73 P).1 (ec47247_4351_1_67 P).1 (ec47247_4351_1_128 P)

omit hL in
theorem ec47247_4351_1_165 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_4351_1_18 ec47247_4351_1_79 ec47247_4351_1_0 ec47247_4351_1_35 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec47247_4351_1_18 ec47247_4351_1_79 ec47247_4351_1_0 ec47247_4351_1_54 ec47247_4351_1_35 ec47247_4351_1_101

omit hL in
@[reducible] noncomputable def ec47247_4351_1_166 :
    Nat :=
  Nat.add ec47247_4351_1_134 ec47247_4351_1_124

omit hL in
@[reducible] noncomputable def ec47247_4351_1_167 :
    Nat :=
  Nat.add ec47247_4351_1_131 ec47247_4351_1_126

omit hL in
@[reducible] noncomputable def ec47247_4351_1_168 :
    Nat :=
  Nat.add ec47247_4351_1_140 ec47247_4351_1_119

omit hL in
@[reducible] noncomputable def ec47247_4351_1_169 :
    Nat :=
  ec47247_4351_1_3 ec47247_4351_1_168

omit hL in
@[reducible] noncomputable def ec47247_4351_1_170 :
    Nat :=
  Nat.add ec47247_4351_1_132 ec47247_4351_1_136

omit hL in
@[reducible] noncomputable def ec47247_4351_1_171 :
    Nat :=
  Nat.add ec47247_4351_1_147 ec47247_4351_1_88

omit hL in
@[reducible] noncomputable def ec47247_4351_1_172 :
    Nat :=
  ec47247_4351_1_3 ec47247_4351_1_171

omit hL in
@[reducible] noncomputable def ec47247_4351_1_174 :
    Nat :=
  Nat.add ec47247_4351_1_138 ec47247_4351_1_141

omit hL in
@[reducible] noncomputable def ec47247_4351_1_175 :
    Nat :=
  Nat.add ec47247_4351_1_118 ec47247_4351_1_145

omit hL in
@[reducible] noncomputable def ec47247_4351_1_176 :
    Nat :=
  ec47247_4351_1_3 ec47247_4351_1_174

omit hL in
@[reducible] noncomputable def ec47247_4351_1_177 :
    Nat :=
  ec47247_4351_1_4 ec47247_4351_1_175

omit hL in
@[reducible] noncomputable def ec47247_4351_1_179 :
    Nat :=
  Nat.add ec47247_4351_1_161 ec47247_4351_1_121

omit hL in
@[reducible] noncomputable def ec47247_4351_1_180 :
    Nat :=
  Nat.add ec47247_4351_1_130 ec47247_4351_1_167

omit hL in
@[reducible] noncomputable def ec47247_4351_1_181 :
    Nat :=
  Nat.add ec47247_4351_1_144 ec47247_4351_1_152

omit hL in
@[reducible] noncomputable def ec47247_4351_1_183 :
    Nat :=
  Nat.add ec47247_4351_1_154 ec47247_4351_1_151

omit hL in
@[reducible] noncomputable def ec47247_4351_1_184 :
    Nat :=
  Nat.add ec47247_4351_1_180 ec47247_4351_1_92

omit hL in
@[reducible] noncomputable def ec47247_4351_1_185 :
    Nat :=
  Nat.add ec47247_4351_1_160 ec47247_4351_1_163

omit hL in
@[reducible] noncomputable def ec47247_4351_1_186 :
    Nat :=
  Nat.add ec47247_4351_1_158 ec47247_4351_1_166

omit hL in
@[reducible] noncomputable def ec47247_4351_1_187 :
    Nat :=
  Nat.add ec47247_4351_1_157 ec47247_4351_1_172

omit hL in
@[reducible] noncomputable def ec47247_4351_1_189 :
    Nat :=
  Nat.add ec47247_4351_1_176 ec47247_4351_1_177

omit hL in
@[reducible] noncomputable def ec47247_4351_1_190 :
    Nat :=
  Nat.add ec47247_4351_1_146 ec47247_4351_1_183

omit hL in
@[reducible] noncomputable def ec47247_4351_1_191 :
    Nat :=
  Nat.add ec47247_4351_1_162 ec47247_4351_1_179

omit hL in
@[reducible] noncomputable def ec47247_4351_1_194 :
    Nat :=
  Nat.add ec47247_4351_1_170 ec47247_4351_1_185

omit hL in
@[reducible] noncomputable def ec47247_4351_1_196 :
    Nat :=
  Nat.add ec47247_4351_1_184 ec47247_4351_1_181

omit hL in
@[reducible] noncomputable def ec47247_4351_1_197 :
    Nat :=
  Nat.add ec47247_4351_1_169 ec47247_4351_1_191

omit hL in
@[reducible] noncomputable def ec47247_4351_1_200 :
    Nat :=
  Nat.add ec47247_4351_1_187 ec47247_4351_1_190

omit hL in
@[reducible] noncomputable def ec47247_4351_1_202 :
    Nat :=
  Nat.add ec47247_4351_1_186 ec47247_4351_1_194

omit hL in
@[reducible] noncomputable def ec47247_4351_1_205 :
    Nat :=
  Nat.add ec47247_4351_1_189 ec47247_4351_1_197

omit hL in
theorem ec47247_4351_1_206 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79699068508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79699068508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4351_1_75 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)

omit hL in
theorem ec47247_4351_1_208 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79699068508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79699068508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_4351_1_75 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)

omit hL in
theorem ec47247_4351_1_209 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) ec47247_4351_1_75 (ec47247_4351_1_204 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)

omit hL in
theorem ec47247_4351_1_210 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 79699068508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 79699068508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 79699068508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)

omit hL in
theorem ec47247_4351_1_211 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_4351_1_207 P)

omit hL in
theorem ec47247_4351_1_212 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_4351_1_207 P)

omit hL in
theorem ec47247_4351_1_213 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_4351_1_207 P)

omit hL in
theorem ec47247_4351_1_214 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_4351_1_207 P)

omit hL in
theorem ec47247_4351_1_215 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_4351_1_207 P)

omit hL in
theorem ec47247_4351_1_216 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_4351_1_207 P)

omit hL in
theorem ec47247_4351_1_217 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_4351_1_207 P)

omit hL in
theorem ec47247_4351_1_218 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_4351_1_207 P)

omit hL in
theorem ec47247_4351_1_219 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_4351_1_207 P)

omit hL in
theorem ec47247_4351_1_220 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_4351_1_207 P)

omit hL in
@[reducible] noncomputable def ec47247_4351_1_221 :
    Nat :=
  Nat.add ec47247_4351_1_196 ec47247_4351_1_202

omit hL in
theorem ec47247_4351_1_222 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_4351_1_54 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec47247_4351_1_18 ec47247_4351_1_79 (Nat.add ec47247_4351_1_36 ec47247_4351_1_42) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_4351_1_54 (nat_lit 0) (ec47247_4351_1_22 ec47247_4351_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec47247_4351_1_99) (ec47247_4351_1_98 ec47247_4351_1_0 ec47247_4351_1_54 ec47247_4351_1_35 ec47247_4351_1_101) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_4351_1_99 ec47247_4351_1_36 ec47247_4351_1_42 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_4351_1_99 ec47247_4351_1_31 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_4351_1_99 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_4351_1_21 (nat_lit 0) ec47247_4351_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec47247_4351_1_99) (ec47247_4351_1_97 (nat_lit 1) ec47247_4351_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec47247_4351_1_165) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_4351_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec47247_4351_1_21) ec47247_4351_1_54 ec47247_4351_1_32 ec47247_4351_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_4351_1_99 ec47247_4351_1_21 ec47247_4351_1_23 (nat_lit 1000000) (ec47247_4351_1_98 (nat_lit 1) ec47247_4351_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec47247_4351_1_165)) (ec47247_4351_1_97 ec47247_4351_1_0 ec47247_4351_1_54 ec47247_4351_1_35 ec47247_4351_1_101) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec47247_4351_1_54 ec47247_4351_1_21 Bool.false (nat_lit 1000000) (nat_lit 0) ec47247_4351_1_52)))

omit hL in
@[reducible] noncomputable def ec47247_4351_1_223 :
    Nat :=
  Nat.add ec47247_4351_1_200 ec47247_4351_1_205

omit hL in
theorem ec47247_4351_1_224 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) ec47247_4351_1_74 (ec47247_4351_1_203 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_210 P ec47247_4351_1_74 (ec47247_4351_1_27 P) (ec47247_4351_1_203 P) (ec47247_4351_1_209 P)

omit hL in
theorem ec47247_4351_1_225 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) ec47247_4351_1_71 (ec47247_4351_1_201 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_210 P ec47247_4351_1_71 ec47247_4351_1_56 (ec47247_4351_1_201 P) (ec47247_4351_1_224 P)

omit hL in
theorem ec47247_4351_1_226 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) ec47247_4351_1_68 (ec47247_4351_1_199 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_210 P ec47247_4351_1_68 (ec47247_4351_1_63 P) (ec47247_4351_1_199 P) (ec47247_4351_1_225 P)

omit hL in
theorem ec47247_4351_1_227 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) ec47247_4351_1_62 (ec47247_4351_1_198 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_210 P ec47247_4351_1_62 (ec47247_4351_1_61 P) (ec47247_4351_1_198 P) (ec47247_4351_1_226 P)

omit hL in
theorem ec47247_4351_1_228 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) ec47247_4351_1_60 (ec47247_4351_1_195 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_210 P ec47247_4351_1_60 (ec47247_4351_1_69 P) (ec47247_4351_1_195 P) (ec47247_4351_1_227 P)

omit hL in
theorem ec47247_4351_1_229 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) ec47247_4351_1_57 (ec47247_4351_1_193 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_210 P ec47247_4351_1_57 (ec47247_4351_1_87 P) (ec47247_4351_1_193 P) (ec47247_4351_1_228 P)

omit hL in
theorem ec47247_4351_1_230 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_4351_1_69 P) (ec47247_4351_1_11 P)) ec47247_4351_1_167 → @Eq.{1} Real (ec47247_4351_1_87 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_4351_1_69 P) (ec47247_4351_1_11 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_130 ec47247_4351_1_167) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_212 P (ec47247_4351_1_87 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_4351_1_69 P) (ec47247_4351_1_11 P)) ec47247_4351_1_130 ec47247_4351_1_167 (ec47247_4351_1_208 P ec47247_4351_1_57 (ec47247_4351_1_87 P) (ec47247_4351_1_193 P) (ec47247_4351_1_228 P))

omit hL in
theorem ec47247_4351_1_231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_4351_1_11 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_4351_1_75 ec47247_4351_1_55) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_208 P ec47247_4351_1_55 (ec47247_4351_1_11 P) (ec47247_4351_1_192 P) (ec47247_4351_1_229 P)

omit hL in
theorem ec47247_4351_1_232 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) (ec47247_4351_1_11 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4351_1_75 ec47247_4351_1_55) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_206 P ec47247_4351_1_55 (ec47247_4351_1_11 P) (ec47247_4351_1_192 P) (ec47247_4351_1_229 P)

omit hL in
theorem ec47247_4351_1_233 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) ec47247_4351_1_55 (ec47247_4351_1_192 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_210 P ec47247_4351_1_55 (ec47247_4351_1_11 P) (ec47247_4351_1_192 P) (ec47247_4351_1_229 P)

omit hL in
theorem ec47247_4351_1_234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) ec47247_4351_1_177 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_176 ec47247_4351_1_177) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_211 P ec47247_4351_1_176 ec47247_4351_1_177 Bool.false Bool.true (ec47247_4351_1_214 P ec47247_4351_1_174 Bool.false (nat_lit 393215999) (ec47247_4351_1_220 P ec47247_4351_1_56 (ec47247_4351_1_27 P) ec47247_4351_1_138 ec47247_4351_1_141 (ec47247_4351_1_208 P ec47247_4351_1_71 ec47247_4351_1_56 (ec47247_4351_1_201 P) (ec47247_4351_1_224 P)) (ec47247_4351_1_206 P ec47247_4351_1_74 (ec47247_4351_1_27 P) (ec47247_4351_1_203 P) (ec47247_4351_1_209 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec47247_4351_1_54 (ec47247_4351_1_17 P) (ec47247_4351_1_58 P) ec47247_4351_1_222)))

omit hL in
theorem ec47247_4351_1_235 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_4351_1_70 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_4351_1_75 ec47247_4351_1_53) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_208 P ec47247_4351_1_53 (ec47247_4351_1_70 P) (ec47247_4351_1_188 P) (ec47247_4351_1_233 P)

omit hL in
theorem ec47247_4351_1_236 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) ec47247_4351_1_53 (ec47247_4351_1_188 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_210 P ec47247_4351_1_53 (ec47247_4351_1_70 P) (ec47247_4351_1_188 P) (ec47247_4351_1_233 P)

omit hL in
theorem ec47247_4351_1_237 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) (ec47247_4351_1_70 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4351_1_75 ec47247_4351_1_53) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_206 P ec47247_4351_1_53 (ec47247_4351_1_70 P) (ec47247_4351_1_188 P) (ec47247_4351_1_233 P)

omit hL in
theorem ec47247_4351_1_238 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_4351_1_11 P)) ec47247_4351_1_127 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_4351_1_70 P) (ec47247_4351_1_11 P))) (Nat.add ec47247_4351_1_125 ec47247_4351_1_127) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_213 P (ec47247_4351_1_70 P) (ec47247_4351_1_11 P) ec47247_4351_1_125 ec47247_4351_1_127 (ec47247_4351_1_235 P)

omit hL in
theorem ec47247_4351_1_239 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_4351_1_83 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_4351_1_75 ec47247_4351_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_208 P ec47247_4351_1_47 (ec47247_4351_1_83 P) (ec47247_4351_1_182 P) (ec47247_4351_1_236 P)

omit hL in
theorem ec47247_4351_1_240 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) ec47247_4351_1_47 (ec47247_4351_1_182 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_210 P ec47247_4351_1_47 (ec47247_4351_1_83 P) (ec47247_4351_1_182 P) (ec47247_4351_1_236 P)

omit hL in
theorem ec47247_4351_1_241 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) (ec47247_4351_1_83 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4351_1_75 ec47247_4351_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_206 P ec47247_4351_1_47 (ec47247_4351_1_83 P) (ec47247_4351_1_182 P) (ec47247_4351_1_236 P)

omit hL in
theorem ec47247_4351_1_242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) (ec47247_4351_1_16 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4351_1_75 ec47247_4351_1_40) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_206 P ec47247_4351_1_40 (ec47247_4351_1_16 P) (ec47247_4351_1_178 P) (ec47247_4351_1_240 P)

omit hL in
theorem ec47247_4351_1_243 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) ec47247_4351_1_40 (ec47247_4351_1_178 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_210 P ec47247_4351_1_40 (ec47247_4351_1_16 P) (ec47247_4351_1_178 P) (ec47247_4351_1_240 P)

omit hL in
theorem ec47247_4351_1_244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_4351_1_16 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_4351_1_75 ec47247_4351_1_40) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_208 P ec47247_4351_1_40 (ec47247_4351_1_16 P) (ec47247_4351_1_178 P) (ec47247_4351_1_240 P)

omit hL in
theorem ec47247_4351_1_245 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (ec47247_4351_1_87 P) ec47247_4351_1_129 → @LT.lt.{0} Real Real.instLT (ec47247_4351_1_83 P) (ec47247_4351_1_87 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_120 ec47247_4351_1_129) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_218 P (ec47247_4351_1_83 P) (ec47247_4351_1_87 P) ec47247_4351_1_120 ec47247_4351_1_129 (ec47247_4351_1_239 P)

omit hL in
theorem ec47247_4351_1_246 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_4351_1_69 P) (ec47247_4351_1_63 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_132 ec47247_4351_1_136) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_212 P (ec47247_4351_1_69 P) (ec47247_4351_1_63 P) ec47247_4351_1_132 ec47247_4351_1_136 (ec47247_4351_1_208 P ec47247_4351_1_60 (ec47247_4351_1_69 P) (ec47247_4351_1_195 P) (ec47247_4351_1_227 P)) (ec47247_4351_1_206 P ec47247_4351_1_68 (ec47247_4351_1_63 P) (ec47247_4351_1_199 P) (ec47247_4351_1_225 P))

omit hL in
theorem ec47247_4351_1_247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_132 ec47247_4351_1_136) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_246 P (ec47247_4351_1_64 P).2

omit hL in
theorem ec47247_4351_1_248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec47247_4351_1_16 P))) (Nat.mul (nat_lit 300) ec47247_4351_1_117) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_219 P (ec47247_4351_1_16 P) ec47247_4351_1_117 (nat_lit 300) (ec47247_4351_1_244 P)

omit hL in
theorem ec47247_4351_1_249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_4351_1_49 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_4351_1_75 ec47247_4351_1_39) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_208 P ec47247_4351_1_39 (ec47247_4351_1_49 P) (ec47247_4351_1_173 P) (ec47247_4351_1_243 P)

omit hL in
theorem ec47247_4351_1_250 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) ec47247_4351_1_39 (ec47247_4351_1_173 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_210 P ec47247_4351_1_39 (ec47247_4351_1_49 P) (ec47247_4351_1_173 P) (ec47247_4351_1_243 P)

omit hL in
theorem ec47247_4351_1_251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) (ec47247_4351_1_49 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4351_1_75 ec47247_4351_1_39) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_206 P ec47247_4351_1_39 (ec47247_4351_1_49 P) (ec47247_4351_1_173 P) (ec47247_4351_1_243 P)

omit hL in
theorem ec47247_4351_1_252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (ec47247_4351_1_49 P) ec47247_4351_1_115 → @Eq.{1} Real (ec47247_4351_1_49 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec47247_4351_1_16 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_122 ec47247_4351_1_115) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_217 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec47247_4351_1_16 P)) (ec47247_4351_1_49 P) ec47247_4351_1_122 ec47247_4351_1_115 (ec47247_4351_1_248 P)

omit hL in
theorem ec47247_4351_1_253 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_4351_1_49 P))) (Nat.mul (nat_lit 65536) ec47247_4351_1_113) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_219 P (ec47247_4351_1_49 P) ec47247_4351_1_113 (nat_lit 65536) (ec47247_4351_1_249 P)

omit hL in
theorem ec47247_4351_1_254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) ec47247_4351_1_185 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_170 ec47247_4351_1_185) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_211 P ec47247_4351_1_170 ec47247_4351_1_185 Bool.false Bool.false (ec47247_4351_1_247 P)

omit hL in
theorem ec47247_4351_1_255 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) ec47247_4351_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4351_1_75 ec47247_4351_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_206 P ec47247_4351_1_38 ec47247_4351_1_13 (ec47247_4351_1_159 P) (ec47247_4351_1_250 P)

omit hL in
theorem ec47247_4351_1_256 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) ec47247_4351_1_38 (ec47247_4351_1_159 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_210 P ec47247_4351_1_38 ec47247_4351_1_13 (ec47247_4351_1_159 P) (ec47247_4351_1_250 P)

omit hL in
theorem ec47247_4351_1_257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_4351_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_4351_1_75 ec47247_4351_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_208 P ec47247_4351_1_38 ec47247_4351_1_13 (ec47247_4351_1_159 P) (ec47247_4351_1_250 P)

omit hL in
theorem ec47247_4351_1_258 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec47247_4351_1_13)) (Nat.mul (nat_lit 6) ec47247_4351_1_110) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_219 P ec47247_4351_1_13 ec47247_4351_1_110 (nat_lit 6) (ec47247_4351_1_257 P)

omit hL in
theorem ec47247_4351_1_259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec47247_4351_1_13) (Nat.mul (nat_lit 256) ec47247_4351_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_215 P ec47247_4351_1_13 ec47247_4351_1_112 (nat_lit 256) (ec47247_4351_1_255 P)

omit hL in
theorem ec47247_4351_1_260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) ec47247_4351_1_37 (ec47247_4351_1_153 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_210 P ec47247_4351_1_37 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_4351_1_153 P) (ec47247_4351_1_256 P)

omit hL in
theorem ec47247_4351_1_261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_4351_1_75 ec47247_4351_1_37) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_208 P ec47247_4351_1_37 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_4351_1_153 P) (ec47247_4351_1_256 P)

omit hL in
theorem ec47247_4351_1_262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4351_1_75 ec47247_4351_1_37) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_206 P ec47247_4351_1_37 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_4351_1_153 P) (ec47247_4351_1_256 P)

omit hL in
theorem ec47247_4351_1_263 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_4351_1_44 P) ec47247_4351_1_28) ec47247_4351_1_145 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_4351_1_49 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_4351_1_44 P) ec47247_4351_1_28) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_118 ec47247_4351_1_145) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_218 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_4351_1_49 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_4351_1_44 P) ec47247_4351_1_28) ec47247_4351_1_118 ec47247_4351_1_145 (ec47247_4351_1_253 P)

omit hL in
theorem ec47247_4351_1_264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_4351_1_27 P) (ec47247_4351_1_16 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_140 ec47247_4351_1_119) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_220 P (ec47247_4351_1_27 P) (ec47247_4351_1_16 P) ec47247_4351_1_140 ec47247_4351_1_119 (ec47247_4351_1_208 P ec47247_4351_1_74 (ec47247_4351_1_27 P) (ec47247_4351_1_203 P) (ec47247_4351_1_209 P)) (ec47247_4351_1_242 P)

omit hL in
theorem ec47247_4351_1_265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) ec47247_4351_1_10 ec47247_4351_1_104 → @Eq.{1} Real ec47247_4351_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec47247_4351_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_116 ec47247_4351_1_104) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_217 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec47247_4351_1_13) ec47247_4351_1_10 ec47247_4351_1_116 ec47247_4351_1_104 (ec47247_4351_1_258 P)

omit hL in
theorem ec47247_4351_1_266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 360) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 360) ec47247_4351_1_108) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_215 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_4351_1_108 (nat_lit 360) (ec47247_4351_1_262 P)

omit hL in
theorem ec47247_4351_1_267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 380) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 380) ec47247_4351_1_107) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_219 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_4351_1_107 (nat_lit 380) (ec47247_4351_1_261 P)

omit hL in
theorem ec47247_4351_1_268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) ec47247_4351_1_34 ec47247_4351_1_139 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_210 P ec47247_4351_1_34 (ec47247_4351_1_44 P) ec47247_4351_1_139 (ec47247_4351_1_260 P)

omit hL in
theorem ec47247_4351_1_269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_4351_1_44 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_4351_1_75 ec47247_4351_1_34) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_208 P ec47247_4351_1_34 (ec47247_4351_1_44 P) ec47247_4351_1_139 (ec47247_4351_1_260 P)

omit hL in
theorem ec47247_4351_1_270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) (ec47247_4351_1_44 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4351_1_75 ec47247_4351_1_34) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_206 P ec47247_4351_1_34 (ec47247_4351_1_44 P) ec47247_4351_1_139 (ec47247_4351_1_260 P)

omit hL in
theorem ec47247_4351_1_271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_4351_1_12 P))) ec47247_4351_1_109 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec47247_4351_1_207 P) (ec47247_4351_1_12 P) ec47247_4351_1_109 (ec47247_4351_1_266 P)

omit hL in
theorem ec47247_4351_1_272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_4351_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_4351_1_75 ec47247_4351_1_29) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_208 P ec47247_4351_1_29 ec47247_4351_1_10 ec47247_4351_1_123 (ec47247_4351_1_268 P)

omit hL in
theorem ec47247_4351_1_273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) ec47247_4351_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4351_1_75 ec47247_4351_1_29) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_206 P ec47247_4351_1_29 ec47247_4351_1_10 ec47247_4351_1_123 (ec47247_4351_1_268 P)

omit hL in
theorem ec47247_4351_1_274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) ec47247_4351_1_29 ec47247_4351_1_123 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_210 P ec47247_4351_1_29 ec47247_4351_1_10 ec47247_4351_1_123 (ec47247_4351_1_268 P)

omit hL in
theorem ec47247_4351_1_275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) ec47247_4351_1_28 ec47247_4351_1_84 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_4351_1_44 P) ec47247_4351_1_28) (Nat.add ec47247_4351_1_105 ec47247_4351_1_84) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_216 P (ec47247_4351_1_44 P) ec47247_4351_1_28 ec47247_4351_1_105 ec47247_4351_1_84 (ec47247_4351_1_270 P)

omit hL in
theorem ec47247_4351_1_276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_4351_1_108 → @LE.le.{0} Real Real.instLE (ec47247_4351_1_44 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_106 ec47247_4351_1_108) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_220 P (ec47247_4351_1_44 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_4351_1_106 ec47247_4351_1_108 (ec47247_4351_1_269 P)

omit hL in
theorem ec47247_4351_1_277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_140 ec47247_4351_1_119) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_264 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec47247_4351_1_17 P) (ec47247_4351_1_2 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_4351_1_54 (ec47247_4351_1_17 P) ec47247_4351_1_222 (ec47247_4351_1_58 P)))

omit hL in
theorem ec47247_4351_1_278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_4351_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_4351_1_75 ec47247_4351_1_24) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_208 P ec47247_4351_1_24 ec47247_4351_1_8 ec47247_4351_1_100 (ec47247_4351_1_274 P)

omit hL in
theorem ec47247_4351_1_279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) ec47247_4351_1_24 ec47247_4351_1_100 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_210 P ec47247_4351_1_24 ec47247_4351_1_8 ec47247_4351_1_100 (ec47247_4351_1_274 P)

omit hL in
theorem ec47247_4351_1_280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) ec47247_4351_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4351_1_75 ec47247_4351_1_24) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_206 P ec47247_4351_1_24 ec47247_4351_1_8 ec47247_4351_1_100 (ec47247_4351_1_274 P)

omit hL in
theorem ec47247_4351_1_281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (ec47247_4351_1_61 P) ec47247_4351_1_133 → @Eq.{1} Real (ec47247_4351_1_61 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_4351_1_12 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_109 ec47247_4351_1_133) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_217 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_4351_1_12 P)) (ec47247_4351_1_61 P) ec47247_4351_1_109 ec47247_4351_1_133 (ec47247_4351_1_271 P)

omit hL in
theorem ec47247_4351_1_282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_4351_1_70 P) (ec47247_4351_1_61 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_134 ec47247_4351_1_124) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_217 P (ec47247_4351_1_61 P) (ec47247_4351_1_70 P) ec47247_4351_1_134 ec47247_4351_1_124 (ec47247_4351_1_208 P ec47247_4351_1_62 (ec47247_4351_1_61 P) (ec47247_4351_1_198 P) (ec47247_4351_1_226 P)) (ec47247_4351_1_237 P)

omit hL in
theorem ec47247_4351_1_283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_134 ec47247_4351_1_124) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_282 P (ec47247_4351_1_67 P).2

omit hL in
theorem ec47247_4351_1_284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.mul (Nat.succ (nat_lit 393215999)) ec47247_4351_1_168) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_214 P ec47247_4351_1_168 Bool.false (nat_lit 393215999) (ec47247_4351_1_277 P)

omit hL in
theorem ec47247_4351_1_285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_4351_1_69 P) (ec47247_4351_1_11 P)) (Nat.add ec47247_4351_1_131 ec47247_4351_1_126) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_216 P (ec47247_4351_1_69 P) (ec47247_4351_1_11 P) ec47247_4351_1_131 ec47247_4351_1_126 (ec47247_4351_1_206 P ec47247_4351_1_60 (ec47247_4351_1_69 P) (ec47247_4351_1_195 P) (ec47247_4351_1_227 P)) (ec47247_4351_1_232 P)

omit hL in
theorem ec47247_4351_1_286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) ec47247_4351_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4351_1_75 ec47247_4351_1_14) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_206 P ec47247_4351_1_14 ec47247_4351_1_46 ec47247_4351_1_45 (ec47247_4351_1_279 P)

omit hL in
theorem ec47247_4351_1_287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_4351_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_4351_1_75 ec47247_4351_1_14) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_208 P ec47247_4351_1_14 ec47247_4351_1_46 ec47247_4351_1_45 (ec47247_4351_1_279 P)

omit hL in
theorem ec47247_4351_1_288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) ec47247_4351_1_14 ec47247_4351_1_45 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_210 P ec47247_4351_1_14 ec47247_4351_1_46 ec47247_4351_1_45 (ec47247_4351_1_279 P)

omit hL in
theorem ec47247_4351_1_289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec47247_4351_1_8)) (Nat.mul (nat_lit 6) ec47247_4351_1_94) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_219 P ec47247_4351_1_8 ec47247_4351_1_94 (nat_lit 6) (ec47247_4351_1_278 P)

omit hL in
theorem ec47247_4351_1_290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) ec47247_4351_1_191 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_169 ec47247_4351_1_191) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_211 P ec47247_4351_1_169 ec47247_4351_1_191 Bool.false Bool.true (ec47247_4351_1_284 P)

omit hL in
theorem ec47247_4351_1_291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P) ec47247_4351_1_6 ec47247_4351_1_33 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_210 P ec47247_4351_1_6 ec47247_4351_1_9 ec47247_4351_1_33 (ec47247_4351_1_288 P)

omit hL in
theorem ec47247_4351_1_292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_4351_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_4351_1_75 ec47247_4351_1_6) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_208 P ec47247_4351_1_6 ec47247_4351_1_9 ec47247_4351_1_33 (ec47247_4351_1_288 P)

omit hL in
theorem ec47247_4351_1_293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) ec47247_4351_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4351_1_75 ec47247_4351_1_6) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_206 P ec47247_4351_1_6 ec47247_4351_1_9 ec47247_4351_1_33 (ec47247_4351_1_288 P)

omit hL in
theorem ec47247_4351_1_294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_4351_1_46) (Nat.mul (nat_lit 100) ec47247_4351_1_90) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_215 P ec47247_4351_1_46 ec47247_4351_1_90 (nat_lit 100) (ec47247_4351_1_286 P)

omit hL in
theorem ec47247_4351_1_295 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec47247_4351_1_46)) (Nat.mul (nat_lit 594) ec47247_4351_1_91) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_219 P ec47247_4351_1_46 ec47247_4351_1_91 (nat_lit 594) (ec47247_4351_1_287 P)

omit hL in
theorem ec47247_4351_1_296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_4351_1_10) ec47247_4351_1_102 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec47247_4351_1_20 ec47247_4351_1_10)) (Nat.add ec47247_4351_1_103 ec47247_4351_1_102) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_213 P ec47247_4351_1_20 ec47247_4351_1_10 ec47247_4351_1_103 ec47247_4351_1_102 (ec47247_4351_1_289 P)

omit hL in
theorem ec47247_4351_1_297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) ec47247_4351_1_8 ec47247_4351_1_96 → @Eq.{1} Real ec47247_4351_1_8 ec47247_4351_1_46 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_91 ec47247_4351_1_96) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_217 P ec47247_4351_1_46 ec47247_4351_1_8 ec47247_4351_1_91 ec47247_4351_1_96 (ec47247_4351_1_287 P)

omit hL in
theorem ec47247_4351_1_298 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_4351_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_4351_1_75 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_208 P (nat_lit 1) ec47247_4351_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 79699068508)) (ec47247_4351_1_291 P)

omit hL in
theorem ec47247_4351_1_299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 79699068508) ec47247_4351_1_75 (ec47247_4351_1_204 P)) ec47247_4351_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_4351_1_75 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_206 P (nat_lit 1) ec47247_4351_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 79699068508)) (ec47247_4351_1_291 P)

omit hL in
theorem ec47247_4351_1_300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) ec47247_4351_1_56 ec47247_4351_1_137 → @Eq.{1} Real ec47247_4351_1_56 ec47247_4351_1_9 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_86 ec47247_4351_1_137) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_217 P ec47247_4351_1_9 ec47247_4351_1_56 ec47247_4351_1_86 ec47247_4351_1_137 (ec47247_4351_1_292 P)

omit hL in
theorem ec47247_4351_1_301 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec47247_4351_1_13) ec47247_4351_1_114 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec47247_4351_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec47247_4351_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_95 ec47247_4351_1_114) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_220 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec47247_4351_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec47247_4351_1_13) ec47247_4351_1_95 ec47247_4351_1_114 (ec47247_4351_1_295 P)

omit hL in
theorem ec47247_4351_1_302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec47247_4351_1_21) (Nat.mul (nat_lit 1048576) ec47247_4351_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_215 P ec47247_4351_1_21 ec47247_4351_1_80 (nat_lit 1048576) (ec47247_4351_1_299 P)

omit hL in
theorem ec47247_4351_1_303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec47247_4351_1_21)) (Nat.mul (nat_lit 69) ec47247_4351_1_81) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_219 P ec47247_4351_1_21 ec47247_4351_1_81 (nat_lit 69) (ec47247_4351_1_298 P)

omit hL in
theorem ec47247_4351_1_304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_4351_1_83 P) (ec47247_4351_1_87 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_120 ec47247_4351_1_129) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_245 P (ec47247_4351_1_206 P ec47247_4351_1_57 (ec47247_4351_1_87 P) (ec47247_4351_1_193 P) (ec47247_4351_1_228 P))

omit hL in
theorem ec47247_4351_1_305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_4351_1_70 P) (ec47247_4351_1_11 P))) (Nat.add ec47247_4351_1_125 ec47247_4351_1_127) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_238 P (ec47247_4351_1_231 P)

omit hL in
theorem ec47247_4351_1_306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_4351_1_21 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add (nat_lit 0) ec47247_4351_1_80) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_218 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_4351_1_21 (nat_lit 0) ec47247_4351_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_4351_1_207 P)) (ec47247_4351_1_299 P)

omit hL in
theorem ec47247_4351_1_307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add (nat_lit 0) ec47247_4351_1_80) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_306 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hL in
theorem ec47247_4351_1_308 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_4351_1_46) ec47247_4351_1_93 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec47247_4351_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_4351_1_46) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_89 ec47247_4351_1_93) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_218 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec47247_4351_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_4351_1_46) ec47247_4351_1_89 ec47247_4351_1_93 (ec47247_4351_1_303 P)

omit hL in
theorem ec47247_4351_1_309 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_4351_1_63 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 380) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_135 ec47247_4351_1_111) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_212 P (ec47247_4351_1_63 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 380) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec47247_4351_1_135 ec47247_4351_1_111 (ec47247_4351_1_208 P ec47247_4351_1_68 (ec47247_4351_1_63 P) (ec47247_4351_1_199 P) (ec47247_4351_1_225 P)) (ec47247_4351_1_267 P)

omit hL in
theorem ec47247_4351_1_310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_135 ec47247_4351_1_111) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_309 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec47247_4351_1_63 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 380) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec47247_4351_1_50 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 380) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec47247_4351_1_43 Bool.false (nat_lit 380) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 380)))))

omit hL in
theorem ec47247_4351_1_311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (ec47247_4351_1_83 P) ec47247_4351_1_121 → @Eq.{1} Real (ec47247_4351_1_83 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_4351_1_70 P) (ec47247_4351_1_11 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_161 ec47247_4351_1_121) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_217 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_4351_1_70 P) (ec47247_4351_1_11 P)) (ec47247_4351_1_83 P) ec47247_4351_1_161 ec47247_4351_1_121 (ec47247_4351_1_305 P)

omit hL in
theorem ec47247_4351_1_312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.mul (Nat.succ (nat_lit 5384212479)) ec47247_4351_1_85) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_214 P ec47247_4351_1_85 Bool.true (nat_lit 5384212479) (ec47247_4351_1_307 P)

omit hL in
theorem ec47247_4351_1_313 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec47247_4351_1_56 ec47247_4351_1_9 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_86 ec47247_4351_1_137) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_300 P (ec47247_4351_1_206 P ec47247_4351_1_71 ec47247_4351_1_56 (ec47247_4351_1_201 P) (ec47247_4351_1_224 P))

omit hL in
theorem ec47247_4351_1_314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_86 ec47247_4351_1_137) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_313 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec47247_4351_1_54 Bool.false (nat_lit 1000000) (nat_lit 1) ec47247_4351_1_52)

omit hL in
theorem ec47247_4351_1_315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_4351_1_61 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_4351_1_12 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_109 ec47247_4351_1_133) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_281 P (ec47247_4351_1_206 P ec47247_4351_1_62 (ec47247_4351_1_61 P) (ec47247_4351_1_198 P) (ec47247_4351_1_226 P))

omit hL in
theorem ec47247_4351_1_316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_109 ec47247_4351_1_133) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_315 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec47247_4351_1_61 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 360) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec47247_4351_1_51 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 360) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec47247_4351_1_41 Bool.false (nat_lit 360) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 360)))))

omit hL in
theorem ec47247_4351_1_317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.mul (Nat.succ (nat_lit 393215999)) ec47247_4351_1_156) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_214 P ec47247_4351_1_156 Bool.false (nat_lit 393215999) (ec47247_4351_1_314 P)

omit hL in
theorem ec47247_4351_1_318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) ec47247_4351_1_163 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_160 ec47247_4351_1_163) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_211 P ec47247_4351_1_160 ec47247_4351_1_163 Bool.false Bool.false (ec47247_4351_1_316 P)

omit hL in
theorem ec47247_4351_1_319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) ec47247_4351_1_172 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_157 ec47247_4351_1_172) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_211 P ec47247_4351_1_157 ec47247_4351_1_172 Bool.false Bool.false (ec47247_4351_1_317 P)

omit hL in
theorem ec47247_4351_1_320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_4351_1_87 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_4351_1_69 P) (ec47247_4351_1_11 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_130 ec47247_4351_1_167) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_230 P (ec47247_4351_1_285 P)

omit hL in
theorem ec47247_4351_1_321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_130 ec47247_4351_1_167) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_320 P ((ec47247_4351_1_72 P).2.2.2.2.2.2.2.2.2.2.1 ((ec47247_4351_1_72 P).1 (ec47247_4351_1_64 P).1 (ec47247_4351_1_128 P)))

omit hL in
theorem ec47247_4351_1_322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_4351_1_49 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec47247_4351_1_16 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_122 ec47247_4351_1_115) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_252 P (ec47247_4351_1_251 P)

omit hL in
theorem ec47247_4351_1_323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_122 ec47247_4351_1_115) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_322 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec47247_4351_1_2 P) ec47247_4351_1_15 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit hL in
theorem ec47247_4351_1_324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) ec47247_4351_1_92 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_180 ec47247_4351_1_92) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_211 P ec47247_4351_1_180 ec47247_4351_1_92 Bool.false Bool.true (ec47247_4351_1_321 P)

omit hL in
theorem ec47247_4351_1_325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.mul (Nat.succ (nat_lit 1310719)) ec47247_4351_1_155) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_214 P ec47247_4351_1_155 Bool.false (nat_lit 1310719) (ec47247_4351_1_323 P)

omit hL in
theorem ec47247_4351_1_326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) ec47247_4351_1_166 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_158 ec47247_4351_1_166) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_211 P ec47247_4351_1_158 ec47247_4351_1_166 Bool.false Bool.false (ec47247_4351_1_325 P)

omit hL in
theorem ec47247_4351_1_327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_4351_1_44 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_106 ec47247_4351_1_108) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_276 P (ec47247_4351_1_262 P)

omit hL in
theorem ec47247_4351_1_328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_106 ec47247_4351_1_108) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_327 P (ec47247_4351_1_1 P).1

omit hL in
theorem ec47247_4351_1_329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec47247_4351_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec47247_4351_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_116 ec47247_4351_1_104) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_265 P (ec47247_4351_1_273 P)

omit hL in
theorem ec47247_4351_1_330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_116 ec47247_4351_1_104) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_329 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

omit hL in
theorem ec47247_4351_1_331 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.mul (Nat.succ (nat_lit 19)) ec47247_4351_1_148) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_214 P ec47247_4351_1_148 Bool.false (nat_lit 19) (ec47247_4351_1_328 P)

omit hL in
theorem ec47247_4351_1_332 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.mul (Nat.succ (nat_lit 393215999)) ec47247_4351_1_150) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_214 P ec47247_4351_1_150 Bool.false (nat_lit 393215999) (ec47247_4351_1_330 P)

omit hL in
theorem ec47247_4351_1_333 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_4351_1_83 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_4351_1_70 P) (ec47247_4351_1_11 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_161 ec47247_4351_1_121) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_311 P (ec47247_4351_1_241 P)

omit hL in
theorem ec47247_4351_1_334 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_161 ec47247_4351_1_121) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_333 P ((ec47247_4351_1_73 P).2.2.2.2.2.2.2.2.2.2.1 (ec47247_4351_1_164 P))

omit hL in
theorem ec47247_4351_1_335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) ec47247_4351_1_151 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_154 ec47247_4351_1_151) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_211 P ec47247_4351_1_154 ec47247_4351_1_151 Bool.false Bool.false (ec47247_4351_1_332 P)

omit hL in
theorem ec47247_4351_1_336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec47247_4351_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec47247_4351_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_95 ec47247_4351_1_114) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_301 P (ec47247_4351_1_259 P)

omit hL in
theorem ec47247_4351_1_337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_95 ec47247_4351_1_114) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_336 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit hL in
theorem ec47247_4351_1_338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.mul (Nat.succ (nat_lit 9215999)) ec47247_4351_1_149) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_214 P ec47247_4351_1_149 Bool.false (nat_lit 9215999) (ec47247_4351_1_337 P)

omit hL in
theorem ec47247_4351_1_339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec47247_4351_1_20 ec47247_4351_1_10)) (Nat.add ec47247_4351_1_103 ec47247_4351_1_102) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_296 P (ec47247_4351_1_272 P)

omit hL in
theorem ec47247_4351_1_340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec47247_4351_1_8 ec47247_4351_1_46 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_91 ec47247_4351_1_96) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_297 P (ec47247_4351_1_280 P)

omit hL in
theorem ec47247_4351_1_341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_91 ec47247_4351_1_96) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_340 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit hL in
theorem ec47247_4351_1_342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) ec47247_4351_1_9 ec47247_4351_1_88 → @Eq.{1} Real ec47247_4351_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec47247_4351_1_20 ec47247_4351_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_147 ec47247_4351_1_88) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_217 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec47247_4351_1_20 ec47247_4351_1_10) ec47247_4351_1_9 ec47247_4351_1_147 ec47247_4351_1_88 (ec47247_4351_1_339 P)

omit hL in
theorem ec47247_4351_1_343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_4351_1_207 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_4351_1_44 P) ec47247_4351_1_28) (Nat.add ec47247_4351_1_105 ec47247_4351_1_84) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_275 P (ec47247_4351_1_302 P)

omit hL in
theorem ec47247_4351_1_344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.mul (Nat.succ (nat_lit 2359295999)) ec47247_4351_1_143) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_214 P ec47247_4351_1_143 Bool.false (nat_lit 2359295999) (ec47247_4351_1_341 P)

omit hL in
theorem ec47247_4351_1_345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) ec47247_4351_1_183 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_146 ec47247_4351_1_183) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_211 P ec47247_4351_1_146 ec47247_4351_1_183 Bool.false Bool.false (ec47247_4351_1_344 P)

omit hL in
theorem ec47247_4351_1_346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec47247_4351_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_4351_1_46) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_89 ec47247_4351_1_93) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_308 P (ec47247_4351_1_294 P)

omit hL in
theorem ec47247_4351_1_350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_160 ec47247_4351_1_163) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_318 P (ec47247_4351_1_310 P)

omit hL in
theorem ec47247_4351_1_351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_158 ec47247_4351_1_166) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_326 P (ec47247_4351_1_283 P)

omit hL in
theorem ec47247_4351_1_352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) ec47247_4351_1_194 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_186 ec47247_4351_1_194) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_211 P ec47247_4351_1_186 ec47247_4351_1_194 Bool.false Bool.false (ec47247_4351_1_351 P)

omit hL in
theorem ec47247_4351_1_353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_180 ec47247_4351_1_92) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_324 P (ec47247_4351_1_312 P)

omit hL in
theorem ec47247_4351_1_354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) ec47247_4351_1_181 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_184 ec47247_4351_1_181) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_211 P ec47247_4351_1_184 ec47247_4351_1_181 Bool.true Bool.true (ec47247_4351_1_353 P)

omit hL in
theorem ec47247_4351_1_355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_4351_1_49 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_4351_1_44 P) ec47247_4351_1_28) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_118 ec47247_4351_1_145) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_263 P (ec47247_4351_1_343 P)

omit hL in
theorem ec47247_4351_1_356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_118 ec47247_4351_1_145) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_355 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec47247_4351_1_44 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec47247_4351_1_2 P) ec47247_4351_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1)

omit hL in
theorem ec47247_4351_1_357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.mul (Nat.succ (nat_lit 19)) ec47247_4351_1_175) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_214 P ec47247_4351_1_175 Bool.true (nat_lit 19) (ec47247_4351_1_356 P)

omit hL in
theorem ec47247_4351_1_358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec47247_4351_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec47247_4351_1_20 ec47247_4351_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_147 ec47247_4351_1_88) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_342 P (ec47247_4351_1_293 P)

omit hL in
theorem ec47247_4351_1_359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_147 ec47247_4351_1_88) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_358 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

omit hL in
theorem ec47247_4351_1_360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.mul (Nat.succ (nat_lit 393215999)) ec47247_4351_1_171) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_214 P ec47247_4351_1_171 Bool.false (nat_lit 393215999) (ec47247_4351_1_359 P)

omit hL in
theorem ec47247_4351_1_361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_170 ec47247_4351_1_185) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_254 P (ec47247_4351_1_350 P)

omit hL in
theorem ec47247_4351_1_362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_176 ec47247_4351_1_177) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_234 P (ec47247_4351_1_357 P)

omit hL in
theorem ec47247_4351_1_363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) ec47247_4351_1_197 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_189 ec47247_4351_1_197) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_211 P ec47247_4351_1_189 ec47247_4351_1_197 Bool.true Bool.true (ec47247_4351_1_362 P)

omit hL in
theorem ec47247_4351_1_364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_154 ec47247_4351_1_151) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_335 P (ec47247_4351_1_338 P)

omit hL in
theorem ec47247_4351_1_366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_157 ec47247_4351_1_172) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_319 P (ec47247_4351_1_360 P)

omit hL in
theorem ec47247_4351_1_367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) ec47247_4351_1_190 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_187 ec47247_4351_1_190) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_211 P ec47247_4351_1_187 ec47247_4351_1_190 Bool.false Bool.false (ec47247_4351_1_366 P)

omit hL in
theorem ec47247_4351_1_368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_146 ec47247_4351_1_183) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_345 P (ec47247_4351_1_364 P)

omit hL in
theorem ec47247_4351_1_369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_186 ec47247_4351_1_194) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_352 P (ec47247_4351_1_361 P)

omit hL in
theorem ec47247_4351_1_372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_187 ec47247_4351_1_190) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_367 P (ec47247_4351_1_368 P)

omit hL in
theorem ec47247_4351_1_373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) ec47247_4351_1_205 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_4351_1_207 P) (Nat.add ec47247_4351_1_200 ec47247_4351_1_205) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_4351_1_211 P ec47247_4351_1_200 ec47247_4351_1_205 Bool.false Bool.true (ec47247_4351_1_372 P)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma card_p0 (hL' : L ≤ P.H) :
    Fintype.card (Prod (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) A)) ≤ C.q ^ 3 := by
  rw [Fintype.card_prod, pow_succ']
  exact Nat.mul_le_mul (card_box C (large_p0 hL) hL') A.card

end

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportSchedule
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

def Range (u : ℝ) : Prop :=
  span P 387 ≤ u ∧ u ≤ 20 * P.H / P.K

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


