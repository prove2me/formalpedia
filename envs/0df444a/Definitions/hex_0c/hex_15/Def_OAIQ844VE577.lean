-- Prove2me | Definitions.hex_0c.hex_15.Def_OAIQ844VE577
-- name    : OAIQ844VE577
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T07:54:50.801297+00:00
-- url     : https://prove2.me/theorems/0c15b0c5-0dbe-5221-8e72-44c2bd43fc02
-- title:
--   Definitions bundle OAIQ844VE577 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 336 declarations of OpenAI's Lean: 47 definitions and 289 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1011`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1026`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1049`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1156`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1203`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1226`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1234`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1298`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1306`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1473`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1629`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1655`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1687`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1700`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1710`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1770`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1788`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1799`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1803`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1805`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1817`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1819`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1902`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1905`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1907`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1925`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2008`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2016`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2156`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2197`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2221`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2336`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2357`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2440`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_2489`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_677`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_843`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_887`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_905` and 7 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CongruenceCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruenceCorrection.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE569`, `OAIQ844VE570`, `OAIQ844VE571` and `OAIQ844VE572` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE584`.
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
import Definitions.hex_ee.hex_53.Def_OAIQ844VE569
import Definitions.hex_08.hex_50.Def_OAIQ844VE570
import Definitions.hex_23.hex_8e.Def_OAIQ844VE571
import Definitions.hex_7f.hex_84.Def_OAIQ844VE572

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
theorem ec85815_5526_1_3470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_528 P C i) (ec85815_5526_1_914 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec85815_5526_1_528 P C i) (ec85815_5526_1_914 P C)) (ec85815_5526_1_3469 P C i hi)

omit hf hc in
theorem ec85815_5526_1_3477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec85815_5526_1_467 m ν) (ec85815_5526_1_528 P C i)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec85815_5526_1_687 P C) (ec85815_5526_1_687 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ ec85815_5526_1_3476 P C f m ν hf hc i (ec85815_5526_1_3470 P C i hi)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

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
@[reducible] noncomputable def ec47247_6126_1_677 :
    Nat :=
  ec47247_6126_1_516 ec47247_6126_1_133

omit hL in
@[reducible] noncomputable def ec47247_6126_1_843 :
    Nat :=
  ec47247_6126_1_812 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_887 :
    Nat :=
  ec47247_6126_1_812 ec47247_6126_1_46

omit hL in
@[reducible] noncomputable def ec47247_6126_1_905 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec47247_6126_1_887

omit hL in
@[reducible] noncomputable def ec47247_6126_1_917 :
    Nat :=
  ec47247_6126_1_812 ec47247_6126_1_106

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1011 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_6126_1_977

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1026 :
    Nat :=
  Nat.add ec47247_6126_1_677 ec47247_6126_1_612

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1049 :
    Nat :=
  ec47247_6126_1_812 ec47247_6126_1_488

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1103 :
    Nat :=
  ec47247_6126_1_812 ec47247_6126_1_585

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1156 :
    Nat :=
  ec47247_6126_1_812 ec47247_6126_1_631

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1203 :
    Nat :=
  ec47247_6126_1_812 ec47247_6126_1_673

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1226 :
    Nat :=
  Nat.add ec47247_6126_1_724 ec47247_6126_1_757

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1234 :
    Nat :=
  ec47247_6126_1_812 ec47247_6126_1_714

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1298 :
    Nat :=
  Nat.mul (nat_lit 380) ec47247_6126_1_1234

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1306 :
    Nat :=
  ec47247_6126_1_812 ec47247_6126_1_740

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1473 :
    Nat :=
  Nat.add ec47247_6126_1_743 ec47247_6126_1_1003

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1629 :
    Nat :=
  Nat.add ec47247_6126_1_1011 ec47247_6126_1_937

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1655 :
    Nat :=
  Nat.add ec47247_6126_1_917 ec47247_6126_1_1046

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1687 :
    Nat :=
  ec47247_6126_1_68 ec47247_6126_1_1655

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1700 :
    Nat :=
  Nat.add ec47247_6126_1_905 ec47247_6126_1_1153

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1710 :
    Nat :=
  ec47247_6126_1_25 ec47247_6126_1_1700

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1770 :
    Nat :=
  Nat.add ec47247_6126_1_1103 ec47247_6126_1_1203

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1788 :
    Nat :=
  Nat.add ec47247_6126_1_1049 ec47247_6126_1_1298

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1799 :
    Nat :=
  Nat.add ec47247_6126_1_1156 ec47247_6126_1_1232

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1803 :
    Nat :=
  Nat.add ec47247_6126_1_1306 ec47247_6126_1_1123

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1805 :
    Nat :=
  ec47247_6126_1_68 ec47247_6126_1_1788

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1817 :
    Nat :=
  ec47247_6126_1_25 ec47247_6126_1_1799

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1819 :
    Nat :=
  ec47247_6126_1_68 ec47247_6126_1_1803

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1902 :
    Nat :=
  Nat.add ec47247_6126_1_978 ec47247_6126_1_1629

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1905 :
    Nat :=
  Nat.add ec47247_6126_1_843 ec47247_6126_1_1708

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1907 :
    Nat :=
  Nat.add ec47247_6126_1_1226 ec47247_6126_1_1473

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1925 :
    Nat :=
  ec47247_6126_1_68 ec47247_6126_1_1905

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2008 :
    Nat :=
  Nat.add ec47247_6126_1_1770 ec47247_6126_1_1001

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2016 :
    Nat :=
  ec47247_6126_1_68 ec47247_6126_1_2008

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2156 :
    Nat :=
  Nat.add ec47247_6126_1_1687 ec47247_6126_1_1805

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2197 :
    Nat :=
  Nat.add ec47247_6126_1_1925 ec47247_6126_1_1710

omit hL in
theorem ec47247_6126_1_2210 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_986 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_986 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6126_1_1093 P).2.2.2.2.2.2.2.2.2.2.1 (ec47247_6126_1_2111 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2221 :
    Nat :=
  Nat.add ec47247_6126_1_1819 ec47247_6126_1_1879

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2336 :
    Nat :=
  Nat.add ec47247_6126_1_1817 ec47247_6126_1_2221

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2357 :
    Nat :=
  Nat.add ec47247_6126_1_2016 ec47247_6126_1_2197

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2440 :
    Nat :=
  Nat.add ec47247_6126_1_1902 ec47247_6126_1_2336

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2489 :
    Nat :=
  Nat.add ec47247_6126_1_2156 ec47247_6126_1_2357

omit hL in
theorem ec47247_6126_1_2874 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1482 (Nat.add ec47247_6126_1_1034 ec47247_6126_1_1834) (Bool.or Bool.true Bool.true) :=
  ec47247_6126_1_1505 ec47247_6126_1_1034 ec47247_6126_1_1834 Bool.true Bool.true (ec47247_6126_1_1491 ec47247_6126_1_965 Bool.true (nat_lit 38399) (ec47247_6126_1_1507 ec47247_6126_1_276 ec47247_6126_1_167 ec47247_6126_1_574 ec47247_6126_1_680 (ec47247_6126_1_1715 (nat_lit 69) ec47247_6126_1_2444) (ec47247_6126_1_1512 ec47247_6126_1_100 ec47247_6126_1_607 (nat_lit 100) (ec47247_6126_1_1479 ec47247_6126_1_109 ec47247_6126_1_100 ec47247_6126_1_735 ec47247_6126_1_2151)) (ec47247_6126_1_321 ec47247_6126_1_1352 (Nat.add ec47247_6126_1_846 ec47247_6126_1_897) ec47247_6126_1_276 ec47247_6126_1_167 (Nat.mul (nat_lit 69) ec47247_6126_1_329) (Nat.mul (nat_lit 100) ec47247_6126_1_522) (ec47247_6126_1_1566 ec47247_6126_1_177 ec47247_6126_1_329 (nat_lit 69) (ec47247_6126_1_1542 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec47247_6126_1_2325)) (ec47247_6126_1_1559 ec47247_6126_1_100 ec47247_6126_1_522 (nat_lit 100) (ec47247_6126_1_1520 ec47247_6126_1_144 ec47247_6126_1_100 ec47247_6126_1_1112 ec47247_6126_1_1552)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_6126_1_1524 ec47247_6126_1_846 ec47247_6126_1_897 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_6126_1_1524 ec47247_6126_1_276 ec47247_6126_1_778 ec47247_6126_1_467 ec47247_6126_1_535 (ec47247_6126_1_1559 ec47247_6126_1_177 ec47247_6126_1_367 (nat_lit 69) (ec47247_6126_1_1520 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec47247_6126_1_2325)) (ec47247_6126_1_1566 ec47247_6126_1_739 ec47247_6126_1_464 (nat_lit 100) (ec47247_6126_1_1542 ec47247_6126_1_27 ec47247_6126_1_739 ec47247_6126_1_432 ec47247_6126_1_2167)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_6126_1_1524 ec47247_6126_1_838 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_6126_1_1524 ec47247_6126_1_739 ec47247_6126_1_100 ec47247_6126_1_425 ec47247_6126_1_524 (ec47247_6126_1_1520 ec47247_6126_1_27 ec47247_6126_1_739 ec47247_6126_1_432 ec47247_6126_1_2167) (ec47247_6126_1_1542 ec47247_6126_1_144 ec47247_6126_1_100 ec47247_6126_1_1112 ec47247_6126_1_1552) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec47247_6126_1_1505 ec47247_6126_1_1092 ec47247_6126_1_1423 Bool.true Bool.false (ec47247_6126_1_1491 ec47247_6126_1_1024 Bool.true (nat_lit 99) (ec47247_6126_1_1507 ec47247_6126_1_258 ec47247_6126_1_184 ec47247_6126_1_569 ec47247_6126_1_696 (ec47247_6126_1_1715 (nat_lit 61479) ec47247_6126_1_2444) (ec47247_6126_1_1512 ec47247_6126_1_91 ec47247_6126_1_664 (nat_lit 6400) (ec47247_6126_1_1479 ec47247_6126_1_223 ec47247_6126_1_91 ec47247_6126_1_968 ec47247_6126_1_1477)) ec47247_6126_1_2813)) (ec47247_6126_1_1491 ec47247_6126_1_1367 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_6126_1_1482 ec47247_6126_1_416 ec47247_6126_1_101 ec47247_6126_1_1054 ec47247_6126_1_532 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec47247_6126_1_1482 ec47247_6126_1_160 ec47247_6126_1_91 ec47247_6126_1_670 ec47247_6126_1_682 (ec47247_6126_1_1496 ec47247_6126_1_100 ec47247_6126_1_614 (nat_lit 6) (ec47247_6126_1_1468 ec47247_6126_1_109 ec47247_6126_1_100 ec47247_6126_1_735 ec47247_6126_1_2151)) (ec47247_6126_1_1468 ec47247_6126_1_223 ec47247_6126_1_91 ec47247_6126_1_968 ec47247_6126_1_1477)) (ec47247_6126_1_1479 ec47247_6126_1_15 ec47247_6126_1_101 ec47247_6126_1_486 ec47247_6126_1_2308) ec47247_6126_1_514)))

omit hL in
theorem ec47247_6126_1_2897 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_6126_1_770 P))) (Nat.mul (nat_lit 65536) ec47247_6126_1_1527) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2622 P (ec47247_6126_1_770 P) ec47247_6126_1_1527 (nat_lit 65536) (ec47247_6126_1_2615 P ec47247_6126_1_758 (ec47247_6126_1_770 P) (ec47247_6126_1_2438 P) (ec47247_6126_1_2856 P))

omit hL in
theorem ec47247_6126_1_2912 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2205 P) (Nat.add ec47247_6126_1_633 ec47247_6126_1_1070) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2208 P ec47247_6126_1_633 ec47247_6126_1_1070 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_2205 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1668 P) (nat_lit 0) ec47247_6126_1_572 (ec47247_6126_1_2207 P) (ec47247_6126_1_2201 P ec47247_6126_1_140 (ec47247_6126_1_1668 P) (ec47247_6126_1_1869 P) (ec47247_6126_1_2200 P)) ((ec47247_6126_1_259 P (ec47247_6126_1_1437 P)).2.2.2.2.1 (ec47247_6126_1_104 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1437 P) (ec47247_6126_1_378 (ec47247_6126_1_2017 P) (ec47247_6126_1_600 ec47247_6126_1_1418) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1437 P) (nat_lit 0) ec47247_6126_1_379 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec47247_6126_1_2069 P)) (ec47247_6126_1_2062 P (nat_lit 1) (ec47247_6126_1_1437 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec47247_6126_1_2539 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec47247_6126_1_2072 P ec47247_6126_1_587 ec47247_6126_1_1418 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_2069 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_155 P) (nat_lit 0) ec47247_6126_1_498 (ec47247_6126_1_2074 P) (ec47247_6126_1_2066 P ec47247_6126_1_13 (ec47247_6126_1_155 P) (ec47247_6126_1_1572 P) (ec47247_6126_1_2439 P)) (ec47247_6126_1_2729 P)) (ec47247_6126_1_2072 P ec47247_6126_1_633 ec47247_6126_1_1066 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_2069 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1197 P) (nat_lit 0) ec47247_6126_1_572 (ec47247_6126_1_2074 P) (ec47247_6126_1_2066 P ec47247_6126_1_140 (ec47247_6126_1_1197 P) (ec47247_6126_1_1686 P) (ec47247_6126_1_2067 P)) (ec47247_6126_1_2215 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6126_1_2069 P) (ec47247_6126_1_1331 P) (ec47247_6126_1_1437 P) ec47247_6126_1_855 ec47247_6126_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_6126_1_2069 P) (ec47247_6126_1_155 P) (ec47247_6126_1_1197 P) ec47247_6126_1_487 ec47247_6126_1_550 (ec47247_6126_1_2062 P ec47247_6126_1_13 (ec47247_6126_1_155 P) (ec47247_6126_1_1572 P) (ec47247_6126_1_2439 P)) (ec47247_6126_1_2062 P ec47247_6126_1_140 (ec47247_6126_1_1197 P) (ec47247_6126_1_1686 P) (ec47247_6126_1_2067 P))) (ec47247_6126_1_2066 P (nat_lit 1) (ec47247_6126_1_1437 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec47247_6126_1_2539 P)) (ec47247_6126_1_1335 P)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6126_1_2205 P) (ec47247_6126_1_1714 P) (ec47247_6126_1_1768 P) ec47247_6126_1_797 ec47247_6126_1_498 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_6126_1_2205 P) (ec47247_6126_1_155 P) (ec47247_6126_1_1668 P) ec47247_6126_1_379 ec47247_6126_1_550 (ec47247_6126_1_2204 P (nat_lit 1) (ec47247_6126_1_155 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec47247_6126_1_2651 P)) (ec47247_6126_1_2204 P ec47247_6126_1_140 (ec47247_6126_1_1668 P) (ec47247_6126_1_1869 P) (ec47247_6126_1_2200 P))) (ec47247_6126_1_2201 P ec47247_6126_1_13 (ec47247_6126_1_1768 P) (ec47247_6126_1_393 P) (ec47247_6126_1_2517 P)) (ec47247_6126_1_1709 P))

omit hL in
theorem ec47247_6126_1_2923 :
    @LT.lt.{0} Real Real.instLT ec47247_6126_1_286 ec47247_6126_1_188 :=
  ec47247_6126_1_431 ec47247_6126_1_1273 (Nat.add ec47247_6126_1_1034 ec47247_6126_1_1834) ec47247_6126_1_286 ec47247_6126_1_188 ec47247_6126_1_558 (Nat.mul (nat_lit 256) ec47247_6126_1_544) (ec47247_6126_1_1512 ec47247_6126_1_177 ec47247_6126_1_484 (nat_lit 3519) (ec47247_6126_1_1479 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec47247_6126_1_2384)) (ec47247_6126_1_1496 ec47247_6126_1_101 ec47247_6126_1_544 (nat_lit 256) (ec47247_6126_1_1468 ec47247_6126_1_15 ec47247_6126_1_101 ec47247_6126_1_486 ec47247_6126_1_2308)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) ec47247_6126_1_2874

omit hL in
theorem ec47247_6126_1_2939 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_956 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1063 ec47247_6126_1_789) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2676 P ec47247_6126_1_789 (ec47247_6126_1_956 P) (ec47247_6126_1_2530 P) (ec47247_6126_1_2865 P)

omit hL in
theorem ec47247_6126_1_2949 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (ec47247_6126_1_923 P) ec47247_6126_1_1850 → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_815 P) (ec47247_6126_1_923 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1590 ec47247_6126_1_1850) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2619 P (ec47247_6126_1_815 P) (ec47247_6126_1_923 P) ec47247_6126_1_1590 ec47247_6126_1_1850 (ec47247_6126_1_2897 P)

omit hL in
theorem ec47247_6126_1_2954 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_235 P) (ec47247_6126_1_126 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1693 ec47247_6126_1_1573) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2625 P (ec47247_6126_1_235 P) (ec47247_6126_1_126 P) ec47247_6126_1_1693 ec47247_6126_1_1573 (ec47247_6126_1_2615 P ec47247_6126_1_1019 (ec47247_6126_1_235 P) (ec47247_6126_1_2566 P) (ec47247_6126_1_2616 P)) (ec47247_6126_1_2617 P ec47247_6126_1_777 (ec47247_6126_1_126 P) (ec47247_6126_1_2457 P) (ec47247_6126_1_2848 P))

omit hL in
theorem ec47247_6126_1_2955 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_271 (ec47247_6126_1_732 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_905 ec47247_6126_1_1153) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2479 P ec47247_6126_1_271 (ec47247_6126_1_732 P) ec47247_6126_1_905 ec47247_6126_1_1153 (ec47247_6126_1_2485 P ec47247_6126_1_177 ec47247_6126_1_887 (nat_lit 18446744073709551616) (ec47247_6126_1_2475 P ec47247_6126_1_46 ec47247_6126_1_177 (ec47247_6126_1_1357 P) (ec47247_6126_1_2844 P))) (ec47247_6126_1_2477 P ec47247_6126_1_631 (ec47247_6126_1_732 P) (ec47247_6126_1_2340 P) (ec47247_6126_1_2783 P))

omit hL in
theorem ec47247_6126_1_2965 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1634 (Nat.add ec47247_6126_1_449 ec47247_6126_1_539) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_6126_1_1634 ec47247_6126_1_286 ec47247_6126_1_188 ec47247_6126_1_449 ec47247_6126_1_539 (ec47247_6126_1_1644 ec47247_6126_1_177 ec47247_6126_1_327 (nat_lit 3519) (ec47247_6126_1_1623 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec47247_6126_1_2331)) (ec47247_6126_1_1645 ec47247_6126_1_101 ec47247_6126_1_491 (nat_lit 256) (ec47247_6126_1_1622 ec47247_6126_1_34 ec47247_6126_1_101 ec47247_6126_1_442 ec47247_6126_1_2217)) ec47247_6126_1_2923

omit hL in
theorem ec47247_6126_1_2966 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_956 P) (ec47247_6126_1_98 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1617 ec47247_6126_1_1678) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2625 P (ec47247_6126_1_956 P) (ec47247_6126_1_98 P) ec47247_6126_1_1617 ec47247_6126_1_1678 (ec47247_6126_1_2615 P ec47247_6126_1_850 (ec47247_6126_1_956 P) (ec47247_6126_1_2473 P) (ec47247_6126_1_2834 P)) (ec47247_6126_1_2617 P ec47247_6126_1_969 (ec47247_6126_1_98 P) (ec47247_6126_1_2557 P) (ec47247_6126_1_2774 P))

omit hL in
theorem ec47247_6126_1_2968 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1617 ec47247_6126_1_1678) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2966 P (ec47247_6126_1_1662 P)

omit hL in
theorem ec47247_6126_1_2969 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1634 ec47247_6126_1_892 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1634 (Nat.add ec47247_6126_1_842 ec47247_6126_1_892) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_6126_1_1634 ec47247_6126_1_842 ec47247_6126_1_892 Bool.true Bool.false ec47247_6126_1_2965

omit hL in
theorem ec47247_6126_1_2982 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1035 P) (ec47247_6126_1_947 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_917 ec47247_6126_1_1046) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2484 P (ec47247_6126_1_1035 P) (ec47247_6126_1_947 P) ec47247_6126_1_917 ec47247_6126_1_1046 (ec47247_6126_1_2475 P ec47247_6126_1_106 (ec47247_6126_1_1035 P) (ec47247_6126_1_1592 P) (ec47247_6126_1_2833 P)) (ec47247_6126_1_2477 P ec47247_6126_1_488 (ec47247_6126_1_947 P) (ec47247_6126_1_2225 P) (ec47247_6126_1_2809 P))

omit hL in
theorem ec47247_6126_1_2983 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_917 ec47247_6126_1_1046) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2982 P (ec47247_6126_1_997 P)

omit hL in
theorem ec47247_6126_1_2992 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (ec47247_6126_1_98 P) ec47247_6126_1_1625 → @LE.le.{0} Real Real.instLE (ec47247_6126_1_956 P) (ec47247_6126_1_98 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1591 ec47247_6126_1_1625) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2685 P (ec47247_6126_1_956 P) (ec47247_6126_1_98 P) ec47247_6126_1_1591 ec47247_6126_1_1625 (ec47247_6126_1_2939 P)

omit hL in
theorem ec47247_6126_1_2994 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1756 P) (ec47247_6126_1_1452 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2628 P) (Nat.add ec47247_6126_1_677 ec47247_6126_1_612) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2635 P (ec47247_6126_1_1756 P) (ec47247_6126_1_1452 P) ec47247_6126_1_677 ec47247_6126_1_612 (ec47247_6126_1_2631 P ec47247_6126_1_133 (ec47247_6126_1_1756 P) (ec47247_6126_1_2361 P) (ec47247_6126_1_2792 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_2628 P) (ec47247_6126_1_1413 P) ec47247_6126_1_530 (nat_lit 2) (ec47247_6126_1_2836 P))

omit hL in
theorem ec47247_6126_1_2999 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1634 (Nat.add ec47247_6126_1_842 ec47247_6126_1_892) (Bool.or Bool.true Bool.false) :=
  ec47247_6126_1_2969 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_6126_1_1634 ec47247_6126_1_834 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_6126_1_1634 ec47247_6126_1_101 ec47247_6126_1_869 ec47247_6126_1_427 ec47247_6126_1_536 (ec47247_6126_1_1623 ec47247_6126_1_34 ec47247_6126_1_101 ec47247_6126_1_442 ec47247_6126_1_2217) (ec47247_6126_1_1622 ec47247_6126_1_108 ec47247_6126_1_869 ec47247_6126_1_730 ec47247_6126_1_1620) ec47247_6126_1_1441))

omit hL in
theorem ec47247_6126_1_3001 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2628 P) (Nat.add ec47247_6126_1_677 ec47247_6126_1_612) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2994 P (ec47247_6126_1_2264 P)

omit hL in
theorem ec47247_6126_1_3003 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.mul (Nat.succ (nat_lit 49)) ec47247_6126_1_1655) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2481 P ec47247_6126_1_1655 Bool.false (nat_lit 49) (ec47247_6126_1_2983 P)

omit hL in
theorem ec47247_6126_1_3006 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1252 P) (ec47247_6126_1_1193 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1485 ec47247_6126_1_1194) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2602 P (ec47247_6126_1_1252 P) (ec47247_6126_1_1193 P) ec47247_6126_1_1485 ec47247_6126_1_1194 (ec47247_6126_1_2600 P (ec47247_6126_1_1197 P) ec47247_6126_1_1436 (nat_lit 4) (ec47247_6126_1_2596 P ec47247_6126_1_854 (ec47247_6126_1_1197 P) (ec47247_6126_1_2550 P) (ec47247_6126_1_2594 P))) (ec47247_6126_1_2593 P ec47247_6126_1_546 (ec47247_6126_1_1193 P) (ec47247_6126_1_2227 P) (ec47247_6126_1_2852 P))

omit hL in
theorem ec47247_6126_1_3013 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_1819 ec47247_6126_1_1879) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2480 P ec47247_6126_1_1819 ec47247_6126_1_1879 Bool.false Bool.false (ec47247_6126_1_2481 P ec47247_6126_1_1803 Bool.false (nat_lit 49) (ec47247_6126_1_2483 P (ec47247_6126_1_964 P) (ec47247_6126_1_1038 P) ec47247_6126_1_1306 ec47247_6126_1_1123 (ec47247_6126_1_2475 P ec47247_6126_1_740 (ec47247_6126_1_964 P) (ec47247_6126_1_2436 P) (ec47247_6126_1_2476 P)) (ec47247_6126_1_2477 P ec47247_6126_1_585 (ec47247_6126_1_1038 P) (ec47247_6126_1_2298 P) (ec47247_6126_1_2797 P)) (ec47247_6126_1_996 P))) (ec47247_6126_1_2481 P ec47247_6126_1_1854 Bool.false (nat_lit 49) (ec47247_6126_1_2483 P (ec47247_6126_1_118 P) (ec47247_6126_1_964 P) ec47247_6126_1_1320 ec47247_6126_1_1284 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec47247_6126_1_2478 P) (ec47247_6126_1_95 P) ec47247_6126_1_1320 (ec47247_6126_1_2482 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1232 (nat_lit 360) (ec47247_6126_1_2769 P))) (ec47247_6126_1_2477 P ec47247_6126_1_740 (ec47247_6126_1_964 P) (ec47247_6126_1_2436 P) (ec47247_6126_1_2476 P)) (ec47247_6126_1_1835 P)))

omit hL in
theorem ec47247_6126_1_3014 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_6126_1_2089) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2624 P ec47247_6126_1_2089 Bool.false (nat_lit 19660799) (ec47247_6126_1_2968 P)

omit hL in
theorem ec47247_6126_1_3028 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1693 ec47247_6126_1_1573) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2954 P (ec47247_6126_1_2746 P)

omit hL in
theorem ec47247_6126_1_3040 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_111 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1020 ec47247_6126_1_774) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2734 P ec47247_6126_1_774 (ec47247_6126_1_111 P) (ec47247_6126_1_2592 P) (ec47247_6126_1_2926 P)

omit hL in
theorem ec47247_6126_1_3044 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) ec47247_6126_1_1805 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_1687 ec47247_6126_1_1805) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2480 P ec47247_6126_1_1687 ec47247_6126_1_1805 Bool.false Bool.false (ec47247_6126_1_3003 P)

omit hL in
theorem ec47247_6126_1_3050 :
    @LT.lt.{0} Real Real.instLT ec47247_6126_1_286 ec47247_6126_1_902 :=
  ec47247_6126_1_339 ec47247_6126_1_1458 ec47247_6126_1_1454 ec47247_6126_1_286 ec47247_6126_1_902 ec47247_6126_1_457 ec47247_6126_1_609 (ec47247_6126_1_1645 ec47247_6126_1_177 ec47247_6126_1_388 (nat_lit 3519) (ec47247_6126_1_1622 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec47247_6126_1_2331)) (ec47247_6126_1_1644 ec47247_6126_1_869 ec47247_6126_1_557 (nat_lit 256) (ec47247_6126_1_1623 ec47247_6126_1_108 ec47247_6126_1_869 ec47247_6126_1_730 ec47247_6126_1_1620)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec47247_6126_1_2999

omit hL in
theorem ec47247_6126_1_3063 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2205 P) (Nat.add ec47247_6126_1_470 ec47247_6126_1_1417) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2208 P ec47247_6126_1_470 ec47247_6126_1_1417 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_2205 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_155 P) (nat_lit 0) ec47247_6126_1_331 (ec47247_6126_1_2207 P) (ec47247_6126_1_2201 P (nat_lit 1) (ec47247_6126_1_155 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec47247_6126_1_2651 P)) (ec47247_6126_1_2729 P)) (ec47247_6126_1_2912 P)

omit hL in
theorem ec47247_6126_1_3073 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) ec47247_6126_1_2149 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_2103 ec47247_6126_1_2149) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2626 P ec47247_6126_1_2103 ec47247_6126_1_2149 Bool.false Bool.true (ec47247_6126_1_3014 P)

omit hL in
theorem ec47247_6126_1_3075 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1237 P) (ec47247_6126_1_1135 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_1770 ec47247_6126_1_1001) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2483 P (ec47247_6126_1_1135 P) (ec47247_6126_1_1237 P) ec47247_6126_1_1770 ec47247_6126_1_1001 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_6126_1_2478 P) (ec47247_6126_1_1038 P) (ec47247_6126_1_98 P) ec47247_6126_1_1103 ec47247_6126_1_1203 (ec47247_6126_1_2475 P ec47247_6126_1_585 (ec47247_6126_1_1038 P) (ec47247_6126_1_2298 P) (ec47247_6126_1_2797 P)) (ec47247_6126_1_2475 P ec47247_6126_1_673 (ec47247_6126_1_98 P) (ec47247_6126_1_2391 P) (ec47247_6126_1_2768 P))) (ec47247_6126_1_2477 P ec47247_6126_1_325 (ec47247_6126_1_1237 P) (ec47247_6126_1_2094 P) (ec47247_6126_1_2823 P))

omit hL in
theorem ec47247_6126_1_3076 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_6126_1_2091) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2624 P ec47247_6126_1_2091 Bool.false (nat_lit 19660799) (ec47247_6126_1_3028 P)

omit hL in
theorem ec47247_6126_1_3078 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_1770 ec47247_6126_1_1001) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3075 P (ec47247_6126_1_2209 P)

omit hL in
theorem ec47247_6126_1_3107 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1666 P) (Nat.add ec47247_6126_1_449 ec47247_6126_1_539) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2671 P ec47247_6126_1_3050

omit hL in
theorem ec47247_6126_1_3111 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec47247_6126_1_177)) (Nat.mul (nat_lit 18446744073709551616) ec47247_6126_1_920) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2600 P ec47247_6126_1_177 ec47247_6126_1_920 (nat_lit 18446744073709551616) (ec47247_6126_1_3070 P)

omit hL in
theorem ec47247_6126_1_3114 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.mul (Nat.succ (nat_lit 49)) ec47247_6126_1_2008) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2481 P ec47247_6126_1_2008 Bool.false (nat_lit 49) (ec47247_6126_1_3078 P)

omit hL in
theorem ec47247_6126_1_3116 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) ec47247_6126_1_268 ec47247_6126_1_1221 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_732 P) ec47247_6126_1_268) (Nat.add ec47247_6126_1_1390 ec47247_6126_1_1221) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2627 P (ec47247_6126_1_732 P) ec47247_6126_1_268 ec47247_6126_1_1390 ec47247_6126_1_1221 (ec47247_6126_1_3067 P)

omit hL in
theorem ec47247_6126_1_3118 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1666 P) ec47247_6126_1_892 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1666 P) (Nat.add ec47247_6126_1_842 ec47247_6126_1_892) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2053 P (ec47247_6126_1_3107 P)

omit hL in
theorem ec47247_6126_1_3121 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (ec47247_6126_1_81 P) ec47247_6126_1_1312 → @Eq.{1} Real (ec47247_6126_1_111 P) (ec47247_6126_1_81 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1516 ec47247_6126_1_1312) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2740 P (ec47247_6126_1_111 P) (ec47247_6126_1_81 P) ec47247_6126_1_1516 ec47247_6126_1_1312 (ec47247_6126_1_3040 P)

omit hL in
theorem ec47247_6126_1_3122 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_2394 P) (ec47247_6126_1_2385 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2628 P) (Nat.add ec47247_6126_1_743 ec47247_6126_1_1003) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2635 P (ec47247_6126_1_2394 P) (ec47247_6126_1_2385 P) ec47247_6126_1_743 ec47247_6126_1_1003 (ec47247_6126_1_2631 P ec47247_6126_1_362 (ec47247_6126_1_2394 P) (ec47247_6126_1_2458 P) (ec47247_6126_1_2632 P)) (ec47247_6126_1_2924 P)

omit hL in
theorem ec47247_6126_1_3127 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (ec47247_6126_1_841 P) ec47247_6126_1_1550 → @Eq.{1} Real (ec47247_6126_1_841 P) (ec47247_6126_1_111 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1516 ec47247_6126_1_1550) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2745 P (ec47247_6126_1_111 P) (ec47247_6126_1_841 P) ec47247_6126_1_1516 ec47247_6126_1_1550 (ec47247_6126_1_3040 P)

omit hL in
theorem ec47247_6126_1_3128 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_778 ec47247_6126_1_267 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_1011 ec47247_6126_1_937) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2479 P ec47247_6126_1_778 ec47247_6126_1_267 ec47247_6126_1_1011 ec47247_6126_1_937 (ec47247_6126_1_2485 P ec47247_6126_1_739 ec47247_6126_1_977 (nat_lit 100) (ec47247_6126_1_2475 P ec47247_6126_1_199 ec47247_6126_1_739 (ec47247_6126_1_1923 P) (ec47247_6126_1_2831 P))) (ec47247_6126_1_2482 P ec47247_6126_1_177 ec47247_6126_1_884 (nat_lit 70) (ec47247_6126_1_2847 P))

omit hL in
theorem ec47247_6126_1_3129 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_1011 ec47247_6126_1_937) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3128 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit hL in
theorem ec47247_6126_1_3133 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) ec47247_6126_1_2147 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_2102 ec47247_6126_1_2147) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2626 P ec47247_6126_1_2102 ec47247_6126_1_2147 Bool.false Bool.false (ec47247_6126_1_3076 P)

omit hL in
theorem ec47247_6126_1_3137 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2628 P) (Nat.add ec47247_6126_1_743 ec47247_6126_1_1003) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3122 P (ec47247_6126_1_2386 P)

omit hL in
theorem ec47247_6126_1_3141 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1768 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_378 (ec47247_6126_1_2173 P) ec47247_6126_1_1630 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1768 P) (nat_lit 0) ec47247_6126_1_487 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec47247_6126_1_2205 P)) (ec47247_6126_1_2204 P ec47247_6126_1_13 (ec47247_6126_1_1768 P) (ec47247_6126_1_393 P) (ec47247_6126_1_2517 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec47247_6126_1_3063 P)

omit hL in
theorem ec47247_6126_1_3144 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1768 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1768 P) (ec47247_6126_1_3141 P)

omit hL in
theorem ec47247_6126_1_3145 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec47247_6126_1_1768 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec47247_6126_1_155 P))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec47247_6126_1_1768 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) (ec47247_6126_1_155 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_164 (ec47247_6126_1_1768 P) (ec47247_6126_1_155 P) (ec47247_6126_1_3141 P)

omit hL in
theorem ec47247_6126_1_3148 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_1768 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1768 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec47247_6126_1_1768 P)).2.1 (ec47247_6126_1_3144 P)

omit hL in
theorem ec47247_6126_1_3156 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (ec47247_6126_1_806 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1020 ec47247_6126_1_745) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2733 P ec47247_6126_1_745 (ec47247_6126_1_806 P) (ec47247_6126_1_2567 P) (ec47247_6126_1_3042 P)

omit hL in
theorem ec47247_6126_1_3158 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_963 P) (ec47247_6126_1_1783 P) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6126_1_1768 P) (ec47247_6126_1_212 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6126_1_1768 P) (ec47247_6126_1_212 P)) (ec47247_6126_1_1783 P) (ec47247_6126_1_963 P) (ec47247_6126_1_3145 P)

omit hL in
theorem ec47247_6126_1_3159 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) ec47247_6126_1_2197 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_2016 ec47247_6126_1_2197) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2480 P ec47247_6126_1_2016 ec47247_6126_1_2197 Bool.false Bool.true (ec47247_6126_1_3114 P)

omit hL in
theorem ec47247_6126_1_3161 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2595 P) (ec47247_6126_1_732 P) ec47247_6126_1_1124 → @LT.lt.{0} Real Real.instLT ec47247_6126_1_271 (ec47247_6126_1_732 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_960 ec47247_6126_1_1124) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2602 P ec47247_6126_1_271 (ec47247_6126_1_732 P) ec47247_6126_1_960 ec47247_6126_1_1124 (ec47247_6126_1_3111 P)

omit hL in
theorem ec47247_6126_1_3196 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1237 P)) (ec47247_6126_1_812 ec47247_6126_1_325) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 73786976294838206545800) ec47247_6126_1_788 (Nat.add (Nat.add ec47247_6126_1_2440 ec47247_6126_1_2489) (Nat.mul (Nat.succ n) (Nat.add (ec47247_6126_1_812 ec47247_6126_1_325) (Nat.add ec47247_6126_1_852 ec47247_6126_1_1002))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P)) (Nat.add ec47247_6126_1_2440 ec47247_6126_1_2489) Bool.true → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1681 P) (ec47247_6126_1_1237 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P) (Nat.add ec47247_6126_1_2440 ec47247_6126_1_2489) (ec47247_6126_1_1681 P) (ec47247_6126_1_1237 P) (Nat.add ec47247_6126_1_852 ec47247_6126_1_1002) (ec47247_6126_1_812 ec47247_6126_1_325) (ec47247_6126_1_3130 P)

omit hL in
theorem ec47247_6126_1_3206 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 380) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 380) ec47247_6126_1_1442) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2678 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1442 (nat_lit 380) (ec47247_6126_1_3164 P)

omit hL in
theorem ec47247_6126_1_3218 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1666 P) (Nat.add ec47247_6126_1_842 ec47247_6126_1_892) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3118 P (ec47247_6126_1_2767 P)

omit hL in
theorem ec47247_6126_1_3221 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (ec47247_6126_1_1455 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1063 ec47247_6126_1_626) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2673 P ec47247_6126_1_626 (ec47247_6126_1_1455 P) (ec47247_6126_1_2291 P) (ec47247_6126_1_3165 P)

omit hL in
theorem ec47247_6126_1_3222 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec47247_6126_1_806 P)) (Nat.mul (nat_lit 2) ec47247_6126_1_1462) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2744 P (ec47247_6126_1_806 P) ec47247_6126_1_1462 (nat_lit 2) (ec47247_6126_1_3156 P)

omit hL in
theorem ec47247_6126_1_3227 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1586 ec47247_6126_1_1339) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3170 P (ec47247_6126_1_2746 P)

omit hL in
theorem ec47247_6126_1_3237 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add ec47247_6126_1_1841 ec47247_6126_1_1767) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2424 P ec47247_6126_1_1841 ec47247_6126_1_1767 Bool.false Bool.false (ec47247_6126_1_2416 P ec47247_6126_1_1824 Bool.false (nat_lit 953599) (ec47247_6126_1_2415 P ec47247_6126_1_869 (ec47247_6126_1_235 P) ec47247_6126_1_1154 ec47247_6126_1_1326 (ec47247_6126_1_2406 P ec47247_6126_1_521 ec47247_6126_1_869 (ec47247_6126_1_1877 P) (ec47247_6126_1_2787 P)) (ec47247_6126_1_2757 P) (ec47247_6126_1_2730 P))) (ec47247_6126_1_2416 P ec47247_6126_1_1737 Bool.false (nat_lit 959999) (ec47247_6126_1_2415 P (ec47247_6126_1_235 P) (ec47247_6126_1_126 P) ec47247_6126_1_1347 ec47247_6126_1_874 (ec47247_6126_1_2406 P ec47247_6126_1_761 (ec47247_6126_1_235 P) (ec47247_6126_1_2294 P) (ec47247_6126_1_2670 P)) (ec47247_6126_1_2402 P (nat_lit 1) (ec47247_6126_1_126 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 193422396)) (ec47247_6126_1_2827 P)) (ec47247_6126_1_2746 P)))

omit hL in
theorem ec47247_6126_1_3241 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1035 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1069 ec47247_6126_1_114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2615 P ec47247_6126_1_114 (ec47247_6126_1_1035 P) (ec47247_6126_1_1596 P) (ec47247_6126_1_3200 P)

omit hL in
theorem ec47247_6126_1_3255 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_99 P))) ec47247_6126_1_1488 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec47247_6126_1_2675 P) (ec47247_6126_1_99 P) ec47247_6126_1_1488 (ec47247_6126_1_3206 P)

omit hL in
theorem ec47247_6126_1_3257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_286 (ec47247_6126_1_335 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2664 P (ec47247_6126_1_3218 P)

omit hL in
theorem ec47247_6126_1_3261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_6126_1_1969) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2641 P ec47247_6126_1_1969 Bool.false (nat_lit 19660799) (ec47247_6126_1_3227 P)

omit hL in
theorem ec47247_6126_1_3272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) ec47247_6126_1_2295 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2410 P) (Nat.add ec47247_6126_1_2180 ec47247_6126_1_2295) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2424 P ec47247_6126_1_2180 ec47247_6126_1_2295 Bool.false Bool.false (ec47247_6126_1_3237 P)

omit hL in
theorem ec47247_6126_1_3280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1274 P) (Nat.add ec47247_6126_1_593 ec47247_6126_1_642) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2528 P (ec47247_6126_1_3257 P)

omit hL in
theorem ec47247_6126_1_3283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_98 P)) ec47247_6126_1_1674 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1035 P) (ec47247_6126_1_98 P))) (Nat.add ec47247_6126_1_1222 ec47247_6126_1_1674) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2621 P (ec47247_6126_1_1035 P) (ec47247_6126_1_98 P) ec47247_6126_1_1222 ec47247_6126_1_1674 (ec47247_6126_1_3241 P)

omit hL in
theorem ec47247_6126_1_3284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1274 P) ec47247_6126_1_858 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1274 P) (Nat.add ec47247_6126_1_930 ec47247_6126_1_858) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1933 P (ec47247_6126_1_3280 P)

omit hL in
theorem ec47247_6126_1_3287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1244 P) (ec47247_6126_1_1141 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_843 ec47247_6126_1_1708) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2484 P (ec47247_6126_1_1244 P) (ec47247_6126_1_1141 P) ec47247_6126_1_843 ec47247_6126_1_1708 (ec47247_6126_1_2475 P (nat_lit 1) (ec47247_6126_1_1244 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206545800)) (ec47247_6126_1_2846 P)) (ec47247_6126_1_2875 P)

omit hL in
theorem ec47247_6126_1_3288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_843 ec47247_6126_1_1708) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3287 P (ec47247_6126_1_2210 P)

omit hL in
theorem ec47247_6126_1_3289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (ec47247_6126_1_947 P) ec47247_6126_1_1314 → @Eq.{1} Real (ec47247_6126_1_947 P) (ec47247_6126_1_134 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1488 ec47247_6126_1_1314) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2681 P (ec47247_6126_1_134 P) (ec47247_6126_1_947 P) ec47247_6126_1_1488 ec47247_6126_1_1314 (ec47247_6126_1_3255 P)

omit hL in
theorem ec47247_6126_1_3296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)) (ec47247_6126_1_1244 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1069 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2617 P (nat_lit 1) (ec47247_6126_1_1244 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13955839661557492218057338388480)) (ec47247_6126_1_3279 P)

omit hL in
theorem ec47247_6126_1_3297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec47247_6126_1_177) (Nat.mul (nat_lit 1048576) ec47247_6126_1_1136) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2620 P ec47247_6126_1_177 ec47247_6126_1_1136 (nat_lit 1048576) (ec47247_6126_1_3277 P)

omit hL in
theorem ec47247_6126_1_3301 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.mul (Nat.succ (nat_lit 49)) ec47247_6126_1_1905) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2481 P ec47247_6126_1_1905 Bool.false (nat_lit 49) (ec47247_6126_1_3288 P)

omit hL in
theorem ec47247_6126_1_3305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (ec47247_6126_1_691 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1063 ec47247_6126_1_472) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2673 P ec47247_6126_1_472 (ec47247_6126_1_691 P) (ec47247_6126_1_2160 P) (ec47247_6126_1_3269 P)

omit hL in
theorem ec47247_6126_1_3320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) ec47247_6126_1_1710 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_1925 ec47247_6126_1_1710) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2480 P ec47247_6126_1_1925 ec47247_6126_1_1710 Bool.false Bool.true (ec47247_6126_1_3301 P)

omit hL in
theorem ec47247_6126_1_3333 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1274 P) (Nat.add ec47247_6126_1_930 ec47247_6126_1_858) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3284 P (ec47247_6126_1_2762 P)

omit hL in
theorem ec47247_6126_1_3336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_947 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1063 ec47247_6126_1_368) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2676 P ec47247_6126_1_368 (ec47247_6126_1_947 P) (ec47247_6126_1_2010 P) (ec47247_6126_1_3303 P)

omit hL in
theorem ec47247_6126_1_3338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (ec47247_6126_1_947 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1063 ec47247_6126_1_368) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2673 P ec47247_6126_1_368 (ec47247_6126_1_947 P) (ec47247_6126_1_2010 P) (ec47247_6126_1_3303 P)

omit hL in
theorem ec47247_6126_1_3339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (ec47247_6126_1_1455 P) ec47247_6126_1_1406 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_691 P) (ec47247_6126_1_1455 P)) (Nat.add ec47247_6126_1_1334 ec47247_6126_1_1406) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2677 P (ec47247_6126_1_691 P) (ec47247_6126_1_1455 P) ec47247_6126_1_1334 ec47247_6126_1_1406 (ec47247_6126_1_3305 P)

omit hL in
theorem ec47247_6126_1_3340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_1817 ec47247_6126_1_2221) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2480 P ec47247_6126_1_1817 ec47247_6126_1_2221 Bool.false Bool.false (ec47247_6126_1_2481 P ec47247_6126_1_1799 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_2478 P) (ec47247_6126_1_732 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1156 ec47247_6126_1_1232 (ec47247_6126_1_2475 P ec47247_6126_1_631 (ec47247_6126_1_732 P) (ec47247_6126_1_2340 P) (ec47247_6126_1_2783 P)) (ec47247_6126_1_2769 P) (ec47247_6126_1_90 P))) (ec47247_6126_1_3013 P)

omit hL in
theorem ec47247_6126_1_3349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_956 P) (ec47247_6126_1_98 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1591 ec47247_6126_1_1625) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2992 P (ec47247_6126_1_2673 P ec47247_6126_1_868 (ec47247_6126_1_98 P) (ec47247_6126_1_2561 P) (ec47247_6126_1_2840 P))

omit hL in
theorem ec47247_6126_1_3350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1591 ec47247_6126_1_1625) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3349 P (ec47247_6126_1_1662 P)

omit hL in
theorem ec47247_6126_1_3357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_286 (ec47247_6126_1_194 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2588 P (ec47247_6126_1_3333 P)

omit hL in
theorem ec47247_6126_1_3363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1252 P) (ec47247_6126_1_1193 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1697 ec47247_6126_1_1478) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2682 P (ec47247_6126_1_1252 P) (ec47247_6126_1_1193 P) ec47247_6126_1_1697 ec47247_6126_1_1478 (ec47247_6126_1_2684 P (ec47247_6126_1_1197 P) ec47247_6126_1_1680 (nat_lit 4) (ec47247_6126_1_2676 P ec47247_6126_1_954 (ec47247_6126_1_1197 P) (ec47247_6126_1_2650 P) (ec47247_6126_1_2785 P))) (ec47247_6126_1_3084 P)

omit hL in
theorem ec47247_6126_1_3370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (ec47247_6126_1_1035 P) ec47247_6126_1_1215 → @Eq.{1} Real (ec47247_6126_1_1035 P) (ec47247_6126_1_947 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1313 ec47247_6126_1_1215) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2681 P (ec47247_6126_1_947 P) (ec47247_6126_1_1035 P) ec47247_6126_1_1313 ec47247_6126_1_1215 (ec47247_6126_1_3336 P)

omit hL in
theorem ec47247_6126_1_3377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1597 P) (Nat.add ec47247_6126_1_436 ec47247_6126_1_591) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2653 P (ec47247_6126_1_3357 P)

omit hL in
theorem ec47247_6126_1_3380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1597 P) (Nat.mul (Nat.succ (nat_lit 299)) ec47247_6126_1_849) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1821 P (ec47247_6126_1_3377 P)

omit hL in
theorem ec47247_6126_1_3382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec47247_6126_1_2055) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2680 P ec47247_6126_1_2055 Bool.false (nat_lit 65535) (ec47247_6126_1_3350 P)

omit hL in
theorem ec47247_6126_1_3383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1035 P) (ec47247_6126_1_98 P))) (Nat.add ec47247_6126_1_1222 ec47247_6126_1_1674) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3283 P (ec47247_6126_1_2615 P ec47247_6126_1_969 (ec47247_6126_1_98 P) (ec47247_6126_1_2557 P) (ec47247_6126_1_2774 P))

omit hL in
theorem ec47247_6126_1_3384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1597 P) ec47247_6126_1_940 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1597 P) (Nat.add ec47247_6126_1_898 ec47247_6126_1_940) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2043 P (ec47247_6126_1_3380 P)

omit hL in
theorem ec47247_6126_1_3389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 73786976294838206545800) ec47247_6126_1_788 (Nat.add (Nat.add ec47247_6126_1_2440 ec47247_6126_1_2489) (Nat.mul (Nat.succ n) (Nat.add (ec47247_6126_1_812 ec47247_6126_1_325) (Nat.add ec47247_6126_1_852 ec47247_6126_1_1002))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P)) (Nat.add ec47247_6126_1_2440 ec47247_6126_1_2489) Bool.true → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1681 P) (ec47247_6126_1_1237 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3196 P (ec47247_6126_1_2475 P ec47247_6126_1_325 (ec47247_6126_1_1237 P) (ec47247_6126_1_2094 P) (ec47247_6126_1_2823 P))

omit hL in
theorem ec47247_6126_1_3390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 73786976294838206545800) ec47247_6126_1_788 (Nat.add (Nat.add ec47247_6126_1_2440 ec47247_6126_1_2489) (Nat.mul (Nat.succ (nat_lit 49)) (Nat.add (ec47247_6126_1_812 ec47247_6126_1_325) (Nat.add ec47247_6126_1_852 ec47247_6126_1_1002))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P)) (Nat.add ec47247_6126_1_2440 ec47247_6126_1_2489) Bool.true → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1681 P) (ec47247_6126_1_1237 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3389 P (nat_lit 49)

omit hL in
theorem ec47247_6126_1_3391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206545800) ec47247_6126_1_788 (ec47247_6126_1_2464 P)) (Nat.add ec47247_6126_1_2440 ec47247_6126_1_2489) Bool.true → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1681 P) (ec47247_6126_1_1237 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3390 P (@Eq.refl.{1} Bool Bool.true)

omit hL in
theorem ec47247_6126_1_3392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_1687 ec47247_6126_1_1805) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3044 P (ec47247_6126_1_2481 P ec47247_6126_1_1788 Bool.false (nat_lit 49) (ec47247_6126_1_2484 P (ec47247_6126_1_947 P) (ec47247_6126_1_134 P) ec47247_6126_1_1049 ec47247_6126_1_1298 (ec47247_6126_1_2475 P ec47247_6126_1_488 (ec47247_6126_1_947 P) (ec47247_6126_1_2225 P) (ec47247_6126_1_2809 P)) (ec47247_6126_1_2485 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1234 (nat_lit 380) (ec47247_6126_1_2475 P ec47247_6126_1_714 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_2429 P) (ec47247_6126_1_2710 P))) (ec47247_6126_1_1837 P)))

omit hL in
theorem ec47247_6126_1_3402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (ec47247_6126_1_1035 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1063 ec47247_6126_1_142) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2673 P ec47247_6126_1_142 (ec47247_6126_1_1035 P) (ec47247_6126_1_1577 P) (ec47247_6126_1_3367 P)

omit hL in
theorem ec47247_6126_1_3404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1035 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1063 ec47247_6126_1_142) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2676 P ec47247_6126_1_142 (ec47247_6126_1_1035 P) (ec47247_6126_1_1577 P) (ec47247_6126_1_3367 P)

omit hL in
theorem ec47247_6126_1_3405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1597 P) (Nat.add ec47247_6126_1_898 ec47247_6126_1_940) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3384 P (ec47247_6126_1_2590 P)

omit hL in
theorem ec47247_6126_1_3410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (ec47247_6126_1_1244 P) ec47247_6126_1_1109 → @Eq.{1} Real (ec47247_6126_1_1244 P) (ec47247_6126_1_1141 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1991 ec47247_6126_1_1109) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2623 P (ec47247_6126_1_1141 P) (ec47247_6126_1_1244 P) ec47247_6126_1_1991 ec47247_6126_1_1109 (ec47247_6126_1_3383 P)

omit hL in
theorem ec47247_6126_1_3415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) ec47247_6126_1_2357 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_2156 ec47247_6126_1_2357) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2480 P ec47247_6126_1_2156 ec47247_6126_1_2357 Bool.false Bool.true (ec47247_6126_1_3392 P)

omit hL in
theorem ec47247_6126_1_3420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_291 (ec47247_6126_1_816 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2657 P (ec47247_6126_1_3405 P)

omit hL in
theorem ec47247_6126_1_3427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_98 P)) ec47247_6126_1_1635 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1035 P) (ec47247_6126_1_98 P))) (Nat.add ec47247_6126_1_1217 ec47247_6126_1_1635) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_6126_1_2675 P) (ec47247_6126_1_1035 P) (ec47247_6126_1_98 P) ec47247_6126_1_1217 ec47247_6126_1_1635 (ec47247_6126_1_3404 P)

omit hL in
theorem ec47247_6126_1_3435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_978 ec47247_6126_1_1629) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2480 P ec47247_6126_1_978 ec47247_6126_1_1629 Bool.true Bool.true (ec47247_6126_1_2481 P ec47247_6126_1_925 Bool.true (nat_lit 18446744073709551615929) (ec47247_6126_1_2479 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 (nat_lit 0) ec47247_6126_1_884 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_2478 P)) (ec47247_6126_1_2847 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec47247_6126_1_3129 P)

omit hL in
theorem ec47247_6126_1_3446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1020 ec47247_6126_1_462) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2734 P ec47247_6126_1_462 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_2229 P) (ec47247_6126_1_3413 P)

omit hL in
theorem ec47247_6126_1_3449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (ec47247_6126_1_1244 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1063 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2673 P (nat_lit 1) (ec47247_6126_1_1244 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46519465538770930647838490744)) (ec47247_6126_1_3424 P)

omit hL in
theorem ec47247_6126_1_3454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1881 P) (Nat.add ec47247_6126_1_579 ec47247_6126_1_698) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1893 P ec47247_6126_1_291 (ec47247_6126_1_816 P) ec47247_6126_1_579 ec47247_6126_1_698 (ec47247_6126_1_1892 P ec47247_6126_1_177 ec47247_6126_1_459 (nat_lit 263925) (ec47247_6126_1_1884 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec47247_6126_1_2532 P))) (ec47247_6126_1_1885 P (ec47247_6126_1_770 P) ec47247_6126_1_665 (nat_lit 64) (ec47247_6126_1_1883 P ec47247_6126_1_226 (ec47247_6126_1_770 P) ec47247_6126_1_1424 (ec47247_6126_1_1875 P))) (ec47247_6126_1_3420 P)

omit hL in
theorem ec47247_6126_1_3457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) ec47247_6126_1_2336 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_1902 ec47247_6126_1_2336) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2480 P ec47247_6126_1_1902 ec47247_6126_1_2336 Bool.true Bool.false (ec47247_6126_1_3435 P)

omit hL in
theorem ec47247_6126_1_3458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1881 P) (Nat.mul (Nat.succ (nat_lit 9)) ec47247_6126_1_1014) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1888 P ec47247_6126_1_1014 Bool.true (nat_lit 9) (ec47247_6126_1_3454 P)

omit hL in
theorem ec47247_6126_1_3464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1881 P) ec47247_6126_1_644 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1881 P) (Nat.add ec47247_6126_1_1081 ec47247_6126_1_644) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1891 P ec47247_6126_1_1081 ec47247_6126_1_644 Bool.true Bool.true (ec47247_6126_1_3458 P)

omit hL in
theorem ec47247_6126_1_3473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add (nat_lit 0) ec47247_6126_1_1147) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2682 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 (nat_lit 0) ec47247_6126_1_1147 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_2675 P)) (ec47247_6126_1_3425 P)

omit hL in
theorem ec47247_6126_1_3474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add (nat_lit 0) ec47247_6126_1_1147) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3473 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hL in
theorem ec47247_6126_1_3486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1881 P) (Nat.add ec47247_6126_1_1081 ec47247_6126_1_644) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3464 P (ec47247_6126_1_1888 P ec47247_6126_1_523 Bool.true (nat_lit 2610577) (ec47247_6126_1_1893 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 (nat_lit 0) ec47247_6126_1_421 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_1881 P)) (ec47247_6126_1_2559 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit hL in
theorem ec47247_6126_1_3491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (ec47247_6126_1_1043 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1020 ec47247_6126_1_390) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2733 P ec47247_6126_1_390 (ec47247_6126_1_1043 P) (ec47247_6126_1_2124 P) (ec47247_6126_1_3444 P)

omit hL in
theorem ec47247_6126_1_3494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_271 (ec47247_6126_1_732 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_960 ec47247_6126_1_1124) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3161 P (ec47247_6126_1_2904 P)

omit hL in
theorem ec47247_6126_1_3500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.mul (Nat.succ (nat_lit 11629866384692732660672364543)) ec47247_6126_1_1210) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2680 P ec47247_6126_1_1210 Bool.true (nat_lit 11629866384692732660672364543) (ec47247_6126_1_3474 P)

omit hL in
theorem ec47247_6126_1_3516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (ec47247_6126_1_1090 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1020 ec47247_6126_1_242) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2733 P ec47247_6126_1_242 (ec47247_6126_1_1090 P) (ec47247_6126_1_1910 P) (ec47247_6126_1_3492 P)

omit hL in
theorem ec47247_6126_1_3517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1090 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1020 ec47247_6126_1_242) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2734 P ec47247_6126_1_242 (ec47247_6126_1_1090 P) (ec47247_6126_1_1910 P) (ec47247_6126_1_3492 P)

omit hL in
theorem ec47247_6126_1_3541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_6126_1_1090 P)) (Nat.mul (nat_lit 4) ec47247_6126_1_1195) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2744 P (ec47247_6126_1_1090 P) ec47247_6126_1_1195 (nat_lit 4) (ec47247_6126_1_3516 P)

omit hL in
theorem ec47247_6126_1_3543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1430 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1020 ec47247_6126_1_113) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2734 P ec47247_6126_1_113 (ec47247_6126_1_1430 P) ec47247_6126_1_1102 (ec47247_6126_1_3518 P)

omit hL in
theorem ec47247_6126_1_3547 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (ec47247_6126_1_1043 P) ec47247_6126_1_1257 → @Eq.{1} Real (ec47247_6126_1_1090 P) (ec47247_6126_1_1043 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1219 ec47247_6126_1_1257) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2740 P (ec47247_6126_1_1090 P) (ec47247_6126_1_1043 P) ec47247_6126_1_1219 ec47247_6126_1_1257 (ec47247_6126_1_3517 P)

omit hL in
theorem ec47247_6126_1_3556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1881 P) (Nat.add ec47247_6126_1_1450 ec47247_6126_1_1447) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1891 P ec47247_6126_1_1450 ec47247_6126_1_1447 Bool.true Bool.true (ec47247_6126_1_1891 P ec47247_6126_1_687 ec47247_6126_1_1036 Bool.false Bool.true (ec47247_6126_1_1888 P ec47247_6126_1_634 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_1881 P) ec47247_6126_1_266 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_542 (nat_lit 0) (ec47247_6126_1_1884 P ec47247_6126_1_24 ec47247_6126_1_266 ec47247_6126_1_453 (ec47247_6126_1_2463 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec47247_6126_1_1881 P)) ec47247_6126_1_509)) (ec47247_6126_1_1888 P ec47247_6126_1_973 Bool.true (nat_lit 4095) (ec47247_6126_1_1893 P ec47247_6126_1_802 ec47247_6126_1_292 ec47247_6126_1_679 ec47247_6126_1_531 (ec47247_6126_1_1892 P ec47247_6126_1_739 ec47247_6126_1_630 (nat_lit 10) (ec47247_6126_1_1884 P ec47247_6126_1_123 ec47247_6126_1_739 ec47247_6126_1_813 (ec47247_6126_1_2337 P))) (ec47247_6126_1_1885 P ec47247_6126_1_177 ec47247_6126_1_421 (nat_lit 7) (ec47247_6126_1_2559 P)) ec47247_6126_1_2704))) (ec47247_6126_1_3486 P)

omit hL in
theorem ec47247_6126_1_3566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1652828269004375827054000) ec47247_6126_1_1020 (ec47247_6126_1_2713 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_739) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1020 ec47247_6126_1_26) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2734 P ec47247_6126_1_26 ec47247_6126_1_739 ec47247_6126_1_444 (ec47247_6126_1_3545 P)

omit hL in
theorem ec47247_6126_1_3570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (ec47247_6126_1_1133 P) ec47247_6126_1_1236 → @Eq.{1} Real (ec47247_6126_1_1430 P) (ec47247_6126_1_1133 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1158 ec47247_6126_1_1236) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2740 P (ec47247_6126_1_1430 P) (ec47247_6126_1_1133 P) ec47247_6126_1_1158 ec47247_6126_1_1236 (ec47247_6126_1_3543 P)

omit hL in
theorem ec47247_6126_1_3571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1197 P) ec47247_6126_1_268) (Nat.add ec47247_6126_1_1673 ec47247_6126_1_1196) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2677 P (ec47247_6126_1_1197 P) ec47247_6126_1_268 ec47247_6126_1_1673 ec47247_6126_1_1196 (ec47247_6126_1_2817 P) (ec47247_6126_1_3452 P)

omit hL in
theorem ec47247_6126_1_3583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_995 (ec47247_6126_1_770 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10725960) ec47247_6126_1_360 (ec47247_6126_1_1804 P) (Nat.add ec47247_6126_1_1450 ec47247_6126_1_1447) ec47247_6126_1_995 (ec47247_6126_1_770 P) (Nat.add ec47247_6126_1_545 ec47247_6126_1_658) (ec47247_6126_1_394 ec47247_6126_1_226) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_6126_1_1881 P) ec47247_6126_1_266 ec47247_6126_1_801 ec47247_6126_1_545 ec47247_6126_1_658 (ec47247_6126_1_1883 P ec47247_6126_1_24 ec47247_6126_1_266 ec47247_6126_1_453 (ec47247_6126_1_2463 P)) (ec47247_6126_1_1885 P ec47247_6126_1_739 ec47247_6126_1_641 (nat_lit 64) (ec47247_6126_1_1883 P ec47247_6126_1_123 ec47247_6126_1_739 ec47247_6126_1_813 (ec47247_6126_1_2337 P)))) (ec47247_6126_1_1884 P ec47247_6126_1_226 (ec47247_6126_1_770 P) ec47247_6126_1_1424 (ec47247_6126_1_1875 P)) (nat_lit 639) (@Eq.refl.{1} Bool Bool.true) (ec47247_6126_1_3556 P)

omit hL in
theorem ec47247_6126_1_3585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_841 P) (ec47247_6126_1_111 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1516 ec47247_6126_1_1550) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3127 P (ec47247_6126_1_3222 P)

omit hL in
theorem ec47247_6126_1_3586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1516 ec47247_6126_1_1550) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3585 P (ec47247_6126_1_1665 P)

omit hL in
theorem ec47247_6126_1_3592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_6126_1_739)) (Nat.mul (nat_lit 100) ec47247_6126_1_1114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2741 P ec47247_6126_1_739 ec47247_6126_1_1114 (nat_lit 100) (ec47247_6126_1_3566 P)

omit hL in
theorem ec47247_6126_1_3594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1035 P) (ec47247_6126_1_98 P))) (Nat.add ec47247_6126_1_1217 ec47247_6126_1_1635) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3427 P (ec47247_6126_1_2676 P ec47247_6126_1_868 (ec47247_6126_1_98 P) (ec47247_6126_1_2561 P) (ec47247_6126_1_2840 P))

omit hL in
theorem ec47247_6126_1_3596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1797 ec47247_6126_1_944) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3595 P (ec47247_6126_1_2210 P)

omit hL in
theorem ec47247_6126_1_3606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1021 ec47247_6126_1_1816) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3603 P (ec47247_6126_1_2290 P)

omit hL in
theorem ec47247_6126_1_3607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1426 ec47247_6126_1_2012) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3584 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules Bool.false (ec47247_6126_1_169 P) (ec47247_6126_1_155 P)).1 ((ec47247_6126_1_8 P).2 (ec47247_6126_1_2729 P)))

omit hL in
theorem ec47247_6126_1_3608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.mul (Nat.succ (nat_lit 131071)) ec47247_6126_1_2015) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2606 P ec47247_6126_1_2015 Bool.false (nat_lit 131071) (ec47247_6126_1_3596 P)

omit hL in
theorem ec47247_6126_1_3609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (ec47247_6126_1_1244 P) ec47247_6126_1_1110 → @Eq.{1} Real (ec47247_6126_1_1244 P) (ec47247_6126_1_1141 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1960 ec47247_6126_1_1110) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2681 P (ec47247_6126_1_1141 P) (ec47247_6126_1_1244 P) ec47247_6126_1_1960 ec47247_6126_1_1110 (ec47247_6126_1_3594 P)

omit hL in
theorem ec47247_6126_1_3614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6126_1_732 P) ec47247_6126_1_271 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6126_1_732 P) ec47247_6126_1_271) (ec47247_6126_1_770 P) ec47247_6126_1_995 (ec47247_6126_1_107 (nat_lit 64) (ec47247_6126_1_732 P) ec47247_6126_1_177 (ec47247_6126_1_2748 P)) (ec47247_6126_1_3583 P)

omit hL in
theorem ec47247_6126_1_3616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_271 (ec47247_6126_1_732 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec47247_6126_1_732 P) ec47247_6126_1_271 (ec47247_6126_1_3614 P)

omit hL in
theorem ec47247_6126_1_3617 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.mul (Nat.succ (nat_lit 12799)) ec47247_6126_1_2013) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2737 P ec47247_6126_1_2013 Bool.false (nat_lit 12799) (ec47247_6126_1_3586 P)

omit hL in
theorem ec47247_6126_1_3618 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1060 ec47247_6126_1_1904) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3610 P (ec47247_6126_1_2210 P)

omit hL in
theorem ec47247_6126_1_3619 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2732 P) ec47247_6126_1_267 ec47247_6126_1_1115 → @LT.lt.{0} Real Real.instLT ec47247_6126_1_778 ec47247_6126_1_267 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1148 ec47247_6126_1_1115) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2742 P ec47247_6126_1_778 ec47247_6126_1_267 ec47247_6126_1_1148 ec47247_6126_1_1115 (ec47247_6126_1_3592 P)

omit hL in
theorem ec47247_6126_1_3626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.mul (Nat.succ (nat_lit 1)) ec47247_6126_1_2035) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2606 P ec47247_6126_1_2035 Bool.true (nat_lit 1) (ec47247_6126_1_3606 P)

omit hL in
theorem ec47247_6126_1_3629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_732 P) ec47247_6126_1_268) (Nat.add ec47247_6126_1_1390 ec47247_6126_1_1221) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3116 P (ec47247_6126_1_3297 P)

omit hL in
theorem ec47247_6126_1_3635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_6126_1_2185) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2624 P ec47247_6126_1_2185 Bool.false (nat_lit 19660799) (ec47247_6126_1_3607 P)

omit hL in
theorem ec47247_6126_1_3636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) ec47247_6126_1_2054 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_2028 ec47247_6126_1_2054) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2607 P ec47247_6126_1_2028 ec47247_6126_1_2054 Bool.false Bool.true (ec47247_6126_1_3608 P)

omit hL in
theorem ec47247_6126_1_3638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.mul (Nat.succ (nat_lit 49)) ec47247_6126_1_2104) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2576 P ec47247_6126_1_2104 Bool.false (nat_lit 49) (ec47247_6126_1_3618 P)

omit hL in
theorem ec47247_6126_1_3648 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) ec47247_6126_1_1965 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_2026 ec47247_6126_1_1965) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2738 P ec47247_6126_1_2026 ec47247_6126_1_1965 Bool.false Bool.false (ec47247_6126_1_3617 P)

omit hL in
theorem ec47247_6126_1_3679 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_691 P) (ec47247_6126_1_1455 P)) (Nat.add ec47247_6126_1_1334 ec47247_6126_1_1406) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3339 P (ec47247_6126_1_3221 P)

omit hL in
theorem ec47247_6126_1_3706 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_947 P) (ec47247_6126_1_134 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1488 ec47247_6126_1_1314) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3289 P (ec47247_6126_1_3338 P)

omit hL in
theorem ec47247_6126_1_3707 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1488 ec47247_6126_1_1314) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3706 P (ec47247_6126_1_1837 P)

omit hL in
theorem ec47247_6126_1_3708 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_111 P) (ec47247_6126_1_81 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1516 ec47247_6126_1_1312) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3121 P (ec47247_6126_1_3446 P)

omit hL in
theorem ec47247_6126_1_3709 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1516 ec47247_6126_1_1312) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3708 P (ec47247_6126_1_19 P)

omit hL in
theorem ec47247_6126_1_3718 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec47247_6126_1_1928) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2680 P ec47247_6126_1_1928 Bool.false (nat_lit 65535) (ec47247_6126_1_3707 P)

omit hL in
theorem ec47247_6126_1_3721 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.mul (Nat.succ (nat_lit 3199)) ec47247_6126_1_1944) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2737 P ec47247_6126_1_1944 Bool.false (nat_lit 3199) (ec47247_6126_1_3709 P)

omit hL in
theorem ec47247_6126_1_3728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1668 P) (ec47247_6126_1_1717 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1695 ec47247_6126_1_1918) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2683 P (ec47247_6126_1_1668 P) (ec47247_6126_1_1717 P) ec47247_6126_1_1695 ec47247_6126_1_1918 (ec47247_6126_1_2676 P ec47247_6126_1_1017 (ec47247_6126_1_1668 P) (ec47247_6126_1_2659 P) (ec47247_6126_1_2672 P)) (ec47247_6126_1_3679 P)

omit hL in
theorem ec47247_6126_1_3732 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1244 P) (ec47247_6126_1_1141 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1991 ec47247_6126_1_1109) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3410 P (ec47247_6126_1_3296 P)

omit hL in
theorem ec47247_6126_1_3733 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1695 ec47247_6126_1_1918) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3728 P (ec47247_6126_1_2541 P)

omit hL in
theorem ec47247_6126_1_3734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1991 ec47247_6126_1_1109) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3732 P (ec47247_6126_1_2210 P)

omit hL in
theorem ec47247_6126_1_3744 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_6126_1_2138) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2624 P ec47247_6126_1_2138 Bool.false (nat_lit 19660799) (ec47247_6126_1_3734 P)

omit hL in
theorem ec47247_6126_1_3745 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.mul (Nat.succ (nat_lit 3)) ec47247_6126_1_2181) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2680 P ec47247_6126_1_2181 Bool.false (nat_lit 3) (ec47247_6126_1_3733 P)

omit hL in
theorem ec47247_6126_1_3756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1035 P) (ec47247_6126_1_947 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1313 ec47247_6126_1_1215) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3370 P (ec47247_6126_1_3402 P)

omit hL in
theorem ec47247_6126_1_3757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1313 ec47247_6126_1_1215) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3756 P (ec47247_6126_1_997 P)

omit hL in
theorem ec47247_6126_1_3758 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) ec47247_6126_1_2076 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_2195 ec47247_6126_1_2076) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2679 P ec47247_6126_1_2195 ec47247_6126_1_2076 Bool.false Bool.false (ec47247_6126_1_3745 P)

omit hL in
theorem ec47247_6126_1_3766 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_905 ec47247_6126_1_1153) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2955 P (ec47247_6126_1_3616 P)

omit hL in
theorem ec47247_6126_1_3769 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec47247_6126_1_1823) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2680 P ec47247_6126_1_1823 Bool.false (nat_lit 65535) (ec47247_6126_1_3757 P)

omit hL in
theorem ec47247_6126_1_3770 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_1902 ec47247_6126_1_2336) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3457 P (ec47247_6126_1_3340 P)

omit hL in
theorem ec47247_6126_1_3774 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_815 P) (ec47247_6126_1_923 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1590 ec47247_6126_1_1850) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2949 P (ec47247_6126_1_3629 P)

omit hL in
theorem ec47247_6126_1_3775 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1590 ec47247_6126_1_1850) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3774 P (ec47247_6126_1_1045 P)

omit hL in
theorem ec47247_6126_1_3777 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.mul (Nat.succ (nat_lit 999)) ec47247_6126_1_1700) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2481 P ec47247_6126_1_1700 Bool.true (nat_lit 999) (ec47247_6126_1_3766 P)

omit hL in
theorem ec47247_6126_1_3779 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) ec47247_6126_1_1953 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1840 ec47247_6126_1_1953) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2679 P ec47247_6126_1_1840 ec47247_6126_1_1953 Bool.false Bool.false (ec47247_6126_1_3769 P)

omit hL in
theorem ec47247_6126_1_3780 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) ec47247_6126_1_2489 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_2440 ec47247_6126_1_2489) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2480 P ec47247_6126_1_2440 ec47247_6126_1_2489 Bool.true Bool.true (ec47247_6126_1_3770 P)

omit hL in
theorem ec47247_6126_1_3801 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_2130 ec47247_6126_1_1698) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3799 P (ec47247_6126_1_2209 P)

omit hL in
theorem ec47247_6126_1_3803 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_2206 ec47247_6126_1_2114) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3226 P (ec47247_6126_1_3638 P)

omit hL in
theorem ec47247_6126_1_3808 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.mul (Nat.succ (nat_lit 1638399)) ec47247_6126_1_2280) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2721 P ec47247_6126_1_2280 Bool.false (nat_lit 1638399) (ec47247_6126_1_3801 P)

omit hL in
theorem ec47247_6126_1_3823 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1090 P) (ec47247_6126_1_1043 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1219 ec47247_6126_1_1257) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3547 P (ec47247_6126_1_3491 P)

omit hL in
theorem ec47247_6126_1_3824 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1219 ec47247_6126_1_1257) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3823 P (ec47247_6126_1_1044 P)

omit hL in
theorem ec47247_6126_1_3831 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.mul (Nat.succ (nat_lit 102399)) ec47247_6126_1_1812) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2737 P ec47247_6126_1_1812 Bool.false (nat_lit 102399) (ec47247_6126_1_3824 P)

omit hL in
theorem ec47247_6126_1_3834 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1308 P) (ec47247_6126_1_1398 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1166 ec47247_6126_1_1980) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3505 P (ec47247_6126_1_3571 P)

omit hL in
theorem ec47247_6126_1_3835 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1166 ec47247_6126_1_1980) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3834 P (ec47247_6126_1_2290 P)

omit hL in
theorem ec47247_6126_1_3836 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1244 P) (ec47247_6126_1_1141 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1960 ec47247_6126_1_1110) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3609 P (ec47247_6126_1_3449 P)

omit hL in
theorem ec47247_6126_1_3837 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1960 ec47247_6126_1_1110) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3836 P (ec47247_6126_1_2210 P)

omit hL in
theorem ec47247_6126_1_3838 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_2102 ec47247_6126_1_2147) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3133 P (ec47247_6126_1_3744 P)

omit hL in
theorem ec47247_6126_1_3840 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec47247_6126_1_2128) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2680 P ec47247_6126_1_2128 Bool.false (nat_lit 65535) (ec47247_6126_1_3837 P)

omit hL in
theorem ec47247_6126_1_3841 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_2103 ec47247_6126_1_2149) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3073 P (ec47247_6126_1_3775 P)

omit hL in
theorem ec47247_6126_1_3842 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_960 ec47247_6126_1_1124) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3494 P (ec47247_6126_1_3616 P)

omit hL in
theorem ec47247_6126_1_3843 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1430 P) (ec47247_6126_1_1133 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1158 ec47247_6126_1_1236) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3570 P (ec47247_6126_1_3541 P)

omit hL in
theorem ec47247_6126_1_3844 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1158 ec47247_6126_1_1236) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3843 P (ec47247_6126_1_1321 P)

omit hL in
theorem ec47247_6126_1_3845 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.mul (Nat.succ (nat_lit 1260912639)) ec47247_6126_1_1699) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2606 P ec47247_6126_1_1699 Bool.true (nat_lit 1260912639) (ec47247_6126_1_3842 P)

omit hL in
theorem ec47247_6126_1_3846 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1072 ec47247_6126_1_1309) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3508 P (ec47247_6126_1_3616 P)

omit hL in
theorem ec47247_6126_1_3847 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) ec47247_6126_1_2141 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_2137 ec47247_6126_1_2141) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2679 P ec47247_6126_1_2137 ec47247_6126_1_2141 Bool.false Bool.true (ec47247_6126_1_3840 P)

omit hL in
theorem ec47247_6126_1_3848 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) ec47247_6126_1_2345 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_2346 ec47247_6126_1_2345) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2626 P ec47247_6126_1_2346 ec47247_6126_1_2345 Bool.true Bool.false (ec47247_6126_1_3841 P)

omit hL in
theorem ec47247_6126_1_3850 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.mul (Nat.succ (nat_lit 25599)) ec47247_6126_1_1802) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2737 P ec47247_6126_1_1802 Bool.false (nat_lit 25599) (ec47247_6126_1_3844 P)

omit hL in
theorem ec47247_6126_1_3851 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.mul (Nat.succ (nat_lit 599)) ec47247_6126_1_1784) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2576 P ec47247_6126_1_1784 Bool.true (nat_lit 599) (ec47247_6126_1_3846 P)

omit hL in
theorem ec47247_6126_1_3852 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) ec47247_6126_1_1903 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1713 ec47247_6126_1_1903) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2607 P ec47247_6126_1_1713 ec47247_6126_1_1903 Bool.true Bool.true (ec47247_6126_1_3845 P)

omit hL in
theorem ec47247_6126_1_3853 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) ec47247_6126_1_1900 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1809 ec47247_6126_1_1900) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2577 P ec47247_6126_1_1809 ec47247_6126_1_1900 Bool.true Bool.false (ec47247_6126_1_3851 P)

omit hL in
theorem ec47247_6126_1_3854 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) ec47247_6126_1_1827 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1818 ec47247_6126_1_1827) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2738 P ec47247_6126_1_1818 ec47247_6126_1_1827 Bool.false Bool.false (ec47247_6126_1_3850 P)

omit hL in
theorem ec47247_6126_1_3858 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_1925 ec47247_6126_1_1710) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3320 P (ec47247_6126_1_3777 P)

omit hL in
theorem ec47247_6126_1_3861 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_2195 ec47247_6126_1_2076) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3758 P (ec47247_6126_1_3382 P)

omit hL in
theorem ec47247_6126_1_3864 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_778 ec47247_6126_1_267 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1148 ec47247_6126_1_1115) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3619 P (ec47247_6126_1_3613 P)

omit hL in
theorem ec47247_6126_1_3865 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1148 ec47247_6126_1_1115) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3864 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit hL in
theorem ec47247_6126_1_3866 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1200 ec47247_6126_1_1390) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3628 P (ec47247_6126_1_3616 P)

omit hL in
theorem ec47247_6126_1_3868 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_2028 ec47247_6126_1_2054) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3636 P (ec47247_6126_1_3626 P)

omit hL in
theorem ec47247_6126_1_3869 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_2045 ec47247_6126_1_1995) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3796 P (ec47247_6126_1_3261 P)

omit hL in
theorem ec47247_6126_1_3871 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.mul (Nat.succ (nat_lit 189136895998)) ec47247_6126_1_1853) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2624 P ec47247_6126_1_1853 Bool.true (nat_lit 189136895998) (ec47247_6126_1_3866 P)

omit hL in
theorem ec47247_6126_1_3872 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.mul (Nat.succ (nat_lit 850)) ec47247_6126_1_1758) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2737 P ec47247_6126_1_1758 Bool.true (nat_lit 850) (ec47247_6126_1_3865 P)

omit hL in
theorem ec47247_6126_1_3873 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1059 ec47247_6126_1_1107) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3650 P (ec47247_6126_1_3616 P)

omit hL in
theorem ec47247_6126_1_3876 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) ec47247_6126_1_2187 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_2313 ec47247_6126_1_2187) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2607 P ec47247_6126_1_2313 ec47247_6126_1_2187 Bool.true Bool.true (ec47247_6126_1_3868 P)

omit hL in
theorem ec47247_6126_1_3877 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) ec47247_6126_1_2194 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1880 ec47247_6126_1_2194) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2626 P ec47247_6126_1_1880 ec47247_6126_1_2194 Bool.true Bool.false (ec47247_6126_1_3871 P)

omit hL in
theorem ec47247_6126_1_3878 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.mul (Nat.succ (nat_lit 189530111998)) ec47247_6126_1_1725) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2641 P ec47247_6126_1_1725 Bool.true (nat_lit 189530111998) (ec47247_6126_1_3873 P)

omit hL in
theorem ec47247_6126_1_3880 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) ec47247_6126_1_1184 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1779 ec47247_6126_1_1184) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2738 P ec47247_6126_1_1779 ec47247_6126_1_1184 Bool.true Bool.true (ec47247_6126_1_3872 P)

omit hL in
theorem ec47247_6126_1_3882 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) ec47247_6126_1_2077 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_1747 ec47247_6126_1_2077) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2645 P ec47247_6126_1_1747 ec47247_6126_1_2077 Bool.true Bool.false (ec47247_6126_1_3878 P)

omit hL in
theorem ec47247_6126_1_3888 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1898 ec47247_6126_1_2390) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3442 P (ec47247_6126_1_3803 P)

omit hL in
theorem ec47247_6126_1_3889 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1794 ec47247_6126_1_1942) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3887 P (ec47247_6126_1_2541 P)

omit hL in
theorem ec47247_6126_1_3890 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_2026 ec47247_6126_1_1965) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3648 P (ec47247_6126_1_3721 P)

omit hL in
theorem ec47247_6126_1_3892 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) ec47247_6126_1_2502 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_2459 ec47247_6126_1_2502) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2577 P ec47247_6126_1_2459 ec47247_6126_1_2502 Bool.false Bool.true (ec47247_6126_1_3888 P)

omit hL in
theorem ec47247_6126_1_3893 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1205 ec47247_6126_1_1369) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3750 P (ec47247_6126_1_3616 P)

omit hL in
theorem ec47247_6126_1_3894 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.mul (Nat.succ (nat_lit 59)) ec47247_6126_1_2226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2721 P ec47247_6126_1_2226 Bool.false (nat_lit 59) (ec47247_6126_1_3889 P)

omit hL in
theorem ec47247_6126_1_3895 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) ec47247_6126_1_2202 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_2293 ec47247_6126_1_2202) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2738 P ec47247_6126_1_2293 ec47247_6126_1_2202 Bool.false Bool.false (ec47247_6126_1_3890 P)

omit hL in
theorem ec47247_6126_1_3896 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.mul (Nat.succ (nat_lit 630456319)) ec47247_6126_1_1859) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2680 P ec47247_6126_1_1859 Bool.true (nat_lit 630456319) (ec47247_6126_1_3893 P)

omit hL in
theorem ec47247_6126_1_3897 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) ec47247_6126_1_2288 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1882 ec47247_6126_1_2288) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2679 P ec47247_6126_1_1882 ec47247_6126_1_2288 Bool.true Bool.true (ec47247_6126_1_3896 P)

omit hL in
theorem ec47247_6126_1_3902 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_2016 ec47247_6126_1_2197) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3159 P (ec47247_6126_1_3858 P)

omit hL in
theorem ec47247_6126_1_3908 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_1809 ec47247_6126_1_1900) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3853 P (ec47247_6126_1_3373 P)

omit hL in
theorem ec47247_6126_1_3910 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) ec47247_6126_1_2343 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2574 P) (Nat.add ec47247_6126_1_2220 ec47247_6126_1_2343) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2577 P ec47247_6126_1_2220 ec47247_6126_1_2343 Bool.true Bool.false (ec47247_6126_1_3908 P)

omit hL in
theorem ec47247_6126_1_3913 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1840 ec47247_6126_1_1953) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3779 P (ec47247_6126_1_3718 P)

omit hL in
theorem ec47247_6126_1_3915 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) ec47247_6126_1_2366 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_2246 ec47247_6126_1_2366) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2679 P ec47247_6126_1_2246 ec47247_6126_1_2366 Bool.false Bool.false (ec47247_6126_1_3913 P)

omit hL in
theorem ec47247_6126_1_3921 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1657 ec47247_6126_1_2044) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3903 P (ec47247_6126_1_3148 P)

omit hL in
theorem ec47247_6126_1_3923 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.mul (Nat.succ (nat_lit 24)) ec47247_6126_1_2231) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2721 P ec47247_6126_1_2231 Bool.true (nat_lit 24) (ec47247_6126_1_3921 P)

omit hL in
theorem ec47247_6126_1_3925 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) ec47247_6126_1_1922 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_2236 ec47247_6126_1_1922) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2723 P ec47247_6126_1_2236 ec47247_6126_1_1922 Bool.true Bool.true (ec47247_6126_1_3923 P)

omit hL in
theorem ec47247_6126_1_3927 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1880 ec47247_6126_1_2194) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3877 P (ec47247_6126_1_3635 P)

omit hL in
theorem ec47247_6126_1_3928 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_2156 ec47247_6126_1_2357) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3415 P (ec47247_6126_1_3902 P)

omit hL in
theorem ec47247_6126_1_3929 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) ec47247_6126_1_2389 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_2335 ec47247_6126_1_2389) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2626 P ec47247_6126_1_2335 ec47247_6126_1_2389 Bool.true Bool.false (ec47247_6126_1_3927 P)

omit hL in
theorem ec47247_6126_1_3930 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1779 ec47247_6126_1_1184) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3880 P (ec47247_6126_1_3666 P)

omit hL in
theorem ec47247_6126_1_3934 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) ec47247_6126_1_2281 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_2047 ec47247_6126_1_2281) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2738 P ec47247_6126_1_2047 ec47247_6126_1_2281 Bool.true Bool.false (ec47247_6126_1_3930 P)

omit hL in
theorem ec47247_6126_1_3935 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_2283 ec47247_6126_1_2304) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3716 P (ec47247_6126_1_3869 P)

omit hL in
theorem ec47247_6126_1_3936 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) ec47247_6126_1_2508 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2636 P) (Nat.add ec47247_6126_1_2494 ec47247_6126_1_2508) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2645 P ec47247_6126_1_2494 ec47247_6126_1_2508 Bool.true Bool.true (ec47247_6126_1_3935 P)

omit hL in
theorem ec47247_6126_1_3937 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1296 ec47247_6126_1_1403) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3891 P (ec47247_6126_1_3616 P)

omit hL in
theorem ec47247_6126_1_3938 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.mul (Nat.succ (nat_lit 15794175999)) ec47247_6126_1_1906) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2721 P ec47247_6126_1_1906 Bool.true (nat_lit 15794175999) (ec47247_6126_1_3937 P)

omit hL in
theorem ec47247_6126_1_3939 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) (Nat.add ec47247_6126_1_763 ec47247_6126_1_967) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2380 P ec47247_6126_1_271 (ec47247_6126_1_1076 P) ec47247_6126_1_763 ec47247_6126_1_967 (ec47247_6126_1_2376 P ec47247_6126_1_177 ec47247_6126_1_701 (nat_lit 18446744073709551616) (ec47247_6126_1_2371 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5534023222112865487500)) (ec47247_6126_1_2798 P))) (ec47247_6126_1_2754 P) (ec47247_6126_1_3933 P)

omit hL in
theorem ec47247_6126_1_3940 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) (Nat.mul (Nat.succ (nat_lit 74)) ec47247_6126_1_1444) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2377 P ec47247_6126_1_1444 Bool.true (nat_lit 74) (ec47247_6126_1_3939 P)

omit hL in
theorem ec47247_6126_1_3941 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) (Nat.add ec47247_6126_1_1704 ec47247_6126_1_1506) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2379 P ec47247_6126_1_1704 ec47247_6126_1_1506 Bool.false Bool.true (ec47247_6126_1_2377 P ec47247_6126_1_1675 Bool.false (nat_lit 24) (ec47247_6126_1_2378 P (ec47247_6126_1_1091 P) (ec47247_6126_1_111 P) ec47247_6126_1_1015 ec47247_6126_1_1009 (ec47247_6126_1_2376 P (ec47247_6126_1_1043 P) ec47247_6126_1_967 (nat_lit 5) (ec47247_6126_1_2754 P)) (ec47247_6126_1_2374 P ec47247_6126_1_604 (ec47247_6126_1_111 P) (ec47247_6126_1_2333 P) (ec47247_6126_1_2372 P)) (ec47247_6126_1_1917 P))) (ec47247_6126_1_3940 P)

omit hL in
theorem ec47247_6126_1_3942 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_2137 ec47247_6126_1_2141) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3847 P (ec47247_6126_1_3835 P)

omit hL in
theorem ec47247_6126_1_3943 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_2346 ec47247_6126_1_2345) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3848 P (ec47247_6126_1_3838 P)

omit hL in
theorem ec47247_6126_1_3945 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_1818 ec47247_6126_1_1827) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3854 P (ec47247_6126_1_3831 P)

omit hL in
theorem ec47247_6126_1_3947 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) ec47247_6126_1_2393 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_2365 ec47247_6126_1_2393) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2679 P ec47247_6126_1_2365 ec47247_6126_1_2393 Bool.true Bool.true (ec47247_6126_1_3942 P)

omit hL in
theorem ec47247_6126_1_3949 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) ec47247_6126_1_2545 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_2542 ec47247_6126_1_2545) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2626 P ec47247_6126_1_2542 ec47247_6126_1_2545 Bool.true Bool.true (ec47247_6126_1_3943 P)

omit hL in
theorem ec47247_6126_1_3950 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_2122 ec47247_6126_1_2233) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3767 P (ec47247_6126_1_3894 P)

omit hL in
theorem ec47247_6126_1_3951 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) ec47247_6126_1_2512 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_2403 ec47247_6126_1_2512) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2723 P ec47247_6126_1_2403 ec47247_6126_1_2512 Bool.false Bool.true (ec47247_6126_1_3950 P)

omit hL in
theorem ec47247_6126_1_3952 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) (Nat.add ec47247_6126_1_2033 ec47247_6126_1_2078) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2997 P (ec47247_6126_1_3941 P)

omit hL in
theorem ec47247_6126_1_3956 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2478 P) (Nat.add ec47247_6126_1_2440 ec47247_6126_1_2489) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3780 P (ec47247_6126_1_3928 P)

omit hL in
theorem ec47247_6126_1_3957 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_2246 ec47247_6126_1_2366) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3915 P (ec47247_6126_1_3861 P)

omit hL in
theorem ec47247_6126_1_3958 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) (Nat.add ec47247_6126_1_2252 ec47247_6126_1_2319) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3467 P (ec47247_6126_1_3952 P)

omit hL in
theorem ec47247_6126_1_3959 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) ec47247_6126_1_2549 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_2513 ec47247_6126_1_2549) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2679 P ec47247_6126_1_2513 ec47247_6126_1_2549 Bool.false Bool.true (ec47247_6126_1_3957 P)

omit hL in
theorem ec47247_6126_1_3962 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1759 P) (ec47247_6126_1_835 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2947 P (ec47247_6126_1_3958 P)

omit hL in
theorem ec47247_6126_1_3963 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6126_1_798 P) (ec47247_6126_1_1428 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6126_1_798 P) (ec47247_6126_1_1428 P)) (ec47247_6126_1_835 P) (ec47247_6126_1_1759 P) (ec47247_6126_1_164 (ec47247_6126_1_798 P) (ec47247_6126_1_1413 P) (ec47247_6126_1_811 P)) (ec47247_6126_1_3962 P)

omit hL in
theorem ec47247_6126_1_3964 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1428 P) (ec47247_6126_1_798 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec47247_6126_1_798 P) (ec47247_6126_1_1428 P) (ec47247_6126_1_3963 P)

omit hL in
theorem ec47247_6126_1_3967 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1681 P) (ec47247_6126_1_1237 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3391 P (ec47247_6126_1_3956 P)

omit hL in
theorem ec47247_6126_1_3968 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), ec47247_6126_1_1228 P (ec47247_6126_1_1252 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec47247_6126_1_1228 P (ec47247_6126_1_1252 P)) (ec47247_6126_1_1237 P) (ec47247_6126_1_1681 P) (ec47247_6126_1_1333 P (ec47247_6126_1_1197 P) (ec47247_6126_1_2108 P)) (ec47247_6126_1_3967 P)

omit hL in
theorem ec47247_6126_1_3969 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1252 P) (ec47247_6126_1_1193 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec47247_6126_1_1193 P) (ec47247_6126_1_1252 P) (ec47247_6126_1_3968 P)

omit hL in
theorem ec47247_6126_1_3973 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1485 ec47247_6126_1_1194) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3006 P (ec47247_6126_1_3969 P)

omit hL in
theorem ec47247_6126_1_3975 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_2047 ec47247_6126_1_2281) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3934 P (ec47247_6126_1_3906 P)

omit hL in
theorem ec47247_6126_1_3976 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) ec47247_6126_1_2455 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_2430 ec47247_6126_1_2455) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2738 P ec47247_6126_1_2430 ec47247_6126_1_2455 Bool.true Bool.false (ec47247_6126_1_3975 P)

omit hL in
theorem ec47247_6126_1_3977 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1697 ec47247_6126_1_1478) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3363 P (ec47247_6126_1_3969 P)

omit hL in
theorem ec47247_6126_1_3978 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) ec47247_6126_1_1269 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_2065 ec47247_6126_1_1269) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2679 P ec47247_6126_1_2065 ec47247_6126_1_1269 Bool.true Bool.true (ec47247_6126_1_3977 P)

omit hL in
theorem ec47247_6126_1_3979 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_2293 ec47247_6126_1_2202) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3895 P (ec47247_6126_1_3945 P)

omit hL in
theorem ec47247_6126_1_3981 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_2236 ec47247_6126_1_1922) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3925 P (ec47247_6126_1_3938 P)

omit hL in
theorem ec47247_6126_1_3982 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_1769 ec47247_6126_1_1578) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3717 P (ec47247_6126_1_3969 P)

omit hL in
theorem ec47247_6126_1_3983 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) ec47247_6126_1_2466 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_2358 ec47247_6126_1_2466) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2723 P ec47247_6126_1_2358 ec47247_6126_1_2466 Bool.true Bool.true (ec47247_6126_1_3981 P)

omit hL in
theorem ec47247_6126_1_3984 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.mul (Nat.succ (nat_lit 4)) ec47247_6126_1_2118) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2721 P ec47247_6126_1_2118 Bool.true (nat_lit 4) (ec47247_6126_1_3982 P)

omit hL in
theorem ec47247_6126_1_3985 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) ec47247_6126_1_1355 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_2125 ec47247_6126_1_1355) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2723 P ec47247_6126_1_2125 ec47247_6126_1_1355 Bool.true Bool.true (ec47247_6126_1_3984 P)

omit hL in
theorem ec47247_6126_1_3986 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_2065 ec47247_6126_1_1269) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3978 P (ec47247_6126_1_3500 P)

omit hL in
theorem ec47247_6126_1_3987 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) ec47247_6126_1_2292 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_2186 ec47247_6126_1_2292) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2679 P ec47247_6126_1_2186 ec47247_6126_1_2292 Bool.true Bool.true (ec47247_6126_1_3986 P)

omit hL in
theorem ec47247_6126_1_3989 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_1713 ec47247_6126_1_1903) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3852 P (ec47247_6126_1_3973 P)

omit hL in
theorem ec47247_6126_1_3990 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_2125 ec47247_6126_1_1355) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3985 P (ec47247_6126_1_3748 P)

omit hL in
theorem ec47247_6126_1_3991 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) ec47247_6126_1_2426 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2715 P) (Nat.add ec47247_6126_1_2239 ec47247_6126_1_2426) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2723 P ec47247_6126_1_2239 ec47247_6126_1_2426 Bool.true Bool.true (ec47247_6126_1_3990 P)

omit hL in
theorem ec47247_6126_1_3992 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_2313 ec47247_6126_1_2187) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3876 P (ec47247_6126_1_3989 P)

omit hL in
theorem ec47247_6126_1_3993 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2595 P) (Nat.add ec47247_6126_1_2326 ec47247_6126_1_2461) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3867 P (ec47247_6126_1_3992 P)

omit hL in
theorem ec47247_6126_1_3994 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_2430 ec47247_6126_1_2455) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3976 P (ec47247_6126_1_3979 P)

omit hL in
theorem ec47247_6126_1_3995 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) ec47247_6126_1_2688 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2732 P) (Nat.add ec47247_6126_1_2612 ec47247_6126_1_2688) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2738 P ec47247_6126_1_2612 ec47247_6126_1_2688 Bool.true Bool.true (ec47247_6126_1_3994 P)

omit hL in
theorem ec47247_6126_1_3996 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), ec47247_6126_1_1228 P (ec47247_6126_1_1497 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : ec47247_6126_1_1228 P (ec47247_6126_1_1497 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 193422396) ec47247_6126_1_825 (ec47247_6126_1_2367 P) (Nat.add ec47247_6126_1_2487 ec47247_6126_1_2569) (ec47247_6126_1_3826 P (ec47247_6126_1_3653 P (ec47247_6126_1_3272 P (ec47247_6126_1_2424 P ec47247_6126_1_1914 ec47247_6126_1_2075 Bool.false Bool.false (ec47247_6126_1_2416 P ec47247_6126_1_1890 Bool.false (nat_lit 3199) (ec47247_6126_1_2415 P (ec47247_6126_1_770 P) (ec47247_6126_1_92 P) ec47247_6126_1_1391 ec47247_6126_1_1283 (ec47247_6126_1_2406 P ec47247_6126_1_782 (ec47247_6126_1_770 P) (ec47247_6126_1_2328 P) (ec47247_6126_1_2405 P)) (ec47247_6126_1_2402 P ec47247_6126_1_702 (ec47247_6126_1_92 P) (ec47247_6126_1_2254 P) (ec47247_6126_1_2758 P)) (ec47247_6126_1_2751 P))) (ec47247_6126_1_2416 P ec47247_6126_1_2058 Bool.false (nat_lit 3199) (ec47247_6126_1_2930 P (ec47247_6126_1_96 (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_766 P) (ec47247_6126_1_2750 P) (ec47247_6126_1_3311 P (ec47247_6126_1_3955 P (ec47247_6126_1_3892 P (ec47247_6126_1_3910 P (ec47247_6126_1_2577 P ec47247_6126_1_2098 ec47247_6126_1_2148 Bool.false Bool.false (ec47247_6126_1_2576 P ec47247_6126_1_2081 Bool.false (nat_lit 49) (ec47247_6126_1_3677 P (ec47247_6126_1_1460 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec47247_6126_1_130 (ec47247_6126_1_1961 P) (Nat.add ec47247_6126_1_412 ec47247_6126_1_699) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1455 P) (nat_lit 0) (ec47247_6126_1_179 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec47247_6126_1_1999 P)) (ec47247_6126_1_2003 P (nat_lit 1) (ec47247_6126_1_1455 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec47247_6126_1_2399 P)) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_1999 P) ec47247_6126_1_412 ec47247_6126_1_699 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_1999 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1193 P) (nat_lit 0) ec47247_6126_1_317 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_1999 P)) (ec47247_6126_1_2004 P ec47247_6126_1_36 (ec47247_6126_1_1193 P) (ec47247_6126_1_1599 P) (ec47247_6126_1_2001 P)) (ec47247_6126_1_2108 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_1999 P) (ec47247_6126_1_1193 P) (ec47247_6126_1_1497 P) ec47247_6126_1_318 ec47247_6126_1_363 (ec47247_6126_1_2003 P ec47247_6126_1_36 (ec47247_6126_1_1193 P) (ec47247_6126_1_1599 P) (ec47247_6126_1_2001 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_1999 P) (ec47247_6126_1_1455 P) ec47247_6126_1_205 (nat_lit 4) (ec47247_6126_1_2004 P (nat_lit 1) (ec47247_6126_1_1455 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec47247_6126_1_2399 P))) h)))))) (ec47247_6126_1_2576 P ec47247_6126_1_2139 Bool.false (nat_lit 49) (ec47247_6126_1_3555 P (ec47247_6126_1_1333 P (ec47247_6126_1_1455 P) (ec47247_6126_1_2108 P) h))))))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit hL in
theorem ec47247_6126_1_3997 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), (@LT.lt.{0} Real Real.instLT (ec47247_6126_1_1497 P) (ec47247_6126_1_1193 P) → False) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec47247_6126_1_1193 P) (ec47247_6126_1_1497 P) (ec47247_6126_1_3996 P)

omit hL in
theorem ec47247_6126_1_4004 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (ec47247_6126_1_14 (ec47247_6126_1_2073 P) (ec47247_6126_1_1193 P)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec47247_6126_1_2073 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec47247_6126_1_1768 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (ec47247_6126_1_14 (ec47247_6126_1_2073 P) (ec47247_6126_1_1193 P))) ↦ ec47247_6126_1_157 (ec47247_6126_1_2073 P) (ec47247_6126_1_1768 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1193 P) (ec47247_6126_1_2073 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1193 P) (ec47247_6126_1_2108 P)) (ec47247_6126_1_4002 P h)) (ec47247_6126_1_3104 P (ec47247_6126_1_2607 P ec47247_6126_1_2537 ec47247_6126_1_2568 Bool.true Bool.true (ec47247_6126_1_2607 P ec47247_6126_1_2255 ec47247_6126_1_2431 Bool.true Bool.false (ec47247_6126_1_3228 P (ec47247_6126_1_3416 P (ec47247_6126_1_3270 P (ec47247_6126_1_4002 P h)))) (ec47247_6126_1_3804 P)) (ec47247_6126_1_3993 P)))

omit hL in
theorem ec47247_6126_1_4005 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (ec47247_6126_1_14 (ec47247_6126_1_2073 P) (ec47247_6126_1_1193 P)) → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_212 P) (ec47247_6126_1_1768 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (ec47247_6126_1_14 (ec47247_6126_1_2073 P) (ec47247_6126_1_1193 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec47247_6126_1_1768 P) (ec47247_6126_1_212 P) (ec47247_6126_1_3158 P (ec47247_6126_1_3685 P (ec47247_6126_1_3972 P (ec47247_6126_1_3936 P (ec47247_6126_1_2645 P ec47247_6126_1_2338 ec47247_6126_1_2257 Bool.true Bool.true (ec47247_6126_1_2645 P ec47247_6126_1_1912 ec47247_6126_1_2189 Bool.true Bool.false (ec47247_6126_1_2641 P ec47247_6126_1_1886 Bool.true (nat_lit 19660799) (ec47247_6126_1_3409 P (ec47247_6126_1_4003 P h))) (ec47247_6126_1_3387 P)) (ec47247_6126_1_3882 P (ec47247_6126_1_2641 P ec47247_6126_1_2059 Bool.false (nat_lit 19660799) (ec47247_6126_1_3782 P (ec47247_6126_1_4004 P h)))))))))

omit hL in
theorem ec47247_6126_1_4006 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (ec47247_6126_1_14 (ec47247_6126_1_2073 P) (ec47247_6126_1_1193 P)) → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_212 P) (ec47247_6126_1_1768 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (ec47247_6126_1_14 (ec47247_6126_1_2073 P) (ec47247_6126_1_1193 P))) ↦ ec47247_6126_1_4005 P h

omit hL in
theorem ec47247_6126_1_4008 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (ec47247_6126_1_14 (ec47247_6126_1_2073 P) (ec47247_6126_1_1193 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec47247_6126_1_1497 P) (ec47247_6126_1_1193 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_1197 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (ec47247_6126_1_14 (ec47247_6126_1_2073 P) (ec47247_6126_1_1193 P))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec47247_6126_1_1497 P) (ec47247_6126_1_1193 P)) ↦ (ec47247_6126_1_1368 P).1 (ec47247_6126_1_253 P (ec47247_6126_1_343 P (ec47247_6126_1_691 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_324 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_155 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6126_1_691 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec47247_6126_1_615 P).2.2.1 (ec47247_6126_1_89 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec47247_6126_1_691 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6126_1_691 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec47247_6126_1_727 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6126_1_691 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_691 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eq (ec47247_6126_1_727 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec47247_6126_1_691 P)).1 ((ec47247_6126_1_615 P).1 (ec47247_6126_1_104 P) (ec47247_6126_1_89 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 88) ec47247_6126_1_245 (ec47247_6126_1_1670 P) (Nat.add ec47247_6126_1_497 ec47247_6126_1_1456) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_727 P) (nat_lit 0) (ec47247_6126_1_265 ec47247_6126_1_153) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec47247_6126_1_1733 P)) (ec47247_6126_1_1735 P ec47247_6126_1_153 (ec47247_6126_1_727 P) ec47247_6126_1_1164 (ec47247_6126_1_1736 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec47247_6126_1_1741 P ec47247_6126_1_497 ec47247_6126_1_1456 Bool.false Bool.true (ec47247_6126_1_1745 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_266 (nat_lit 0) ec47247_6126_1_375 (ec47247_6126_1_1742 P) (ec47247_6126_1_1728 P (nat_lit 1) ec47247_6126_1_266 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 88)) (ec47247_6126_1_2398 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec47247_6126_1_266 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false))) (ec47247_6126_1_1741 P ec47247_6126_1_646 ec47247_6126_1_1096 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_1733 P) ec47247_6126_1_528 Bool.true (nat_lit 19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_1733 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_739 (nat_lit 0) ec47247_6126_1_414 (ec47247_6126_1_1742 P) (ec47247_6126_1_1728 P ec47247_6126_1_39 ec47247_6126_1_739 ec47247_6126_1_582 (ec47247_6126_1_2276 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec47247_6126_1_139 ec47247_6126_1_1098 (Nat.add ec47247_6126_1_507 ec47247_6126_1_746) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_739 (nat_lit 0) (ec47247_6126_1_175 ec47247_6126_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec47247_6126_1_1280) (ec47247_6126_1_1279 ec47247_6126_1_66 ec47247_6126_1_739 ec47247_6126_1_411 ec47247_6126_1_1267) (nat_lit 99) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_6126_1_1280 ec47247_6126_1_507 ec47247_6126_1_746 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_6126_1_1280 ec47247_6126_1_337 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec47247_6126_1_1280 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 (nat_lit 0) ec47247_6126_1_196 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec47247_6126_1_1280) (ec47247_6126_1_1276 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec47247_6126_1_2056) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_6126_1_1280 ec47247_6126_1_276 ec47247_6126_1_778 ec47247_6126_1_370 ec47247_6126_1_452 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_6126_1_1280 ec47247_6126_1_177 ec47247_6126_1_229 (nat_lit 69) (ec47247_6126_1_1279 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec47247_6126_1_2056)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_6126_1_1280 ec47247_6126_1_739 ec47247_6126_1_295 (nat_lit 100) (ec47247_6126_1_1276 ec47247_6126_1_66 ec47247_6126_1_739 ec47247_6126_1_411 ec47247_6126_1_1267)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))))) (ec47247_6126_1_1745 P (ec47247_6126_1_319 ec47247_6126_1_803) (ec47247_6126_1_727 P) ec47247_6126_1_783 ec47247_6126_1_527 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_6126_1_1733 P) ec47247_6126_1_266 ec47247_6126_1_803 ec47247_6126_1_361 ec47247_6126_1_589 (ec47247_6126_1_1735 P (nat_lit 1) ec47247_6126_1_266 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 88)) (ec47247_6126_1_2398 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_1733 P) ec47247_6126_1_739 ec47247_6126_1_413 (nat_lit 20) (ec47247_6126_1_1735 P ec47247_6126_1_39 ec47247_6126_1_739 ec47247_6126_1_582 (ec47247_6126_1_2276 P)))) (ec47247_6126_1_1728 P ec47247_6126_1_153 (ec47247_6126_1_727 P) ec47247_6126_1_1164 (ec47247_6126_1_1736 P)) (ec47247_6126_1_96 (nat_lit 20) (nat_lit 0) ec47247_6126_1_177 (ec47247_6126_1_691 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec47247_6126_1_3901 P (ec47247_6126_1_2723 P ec47247_6126_1_2747 ec47247_6126_1_2756 Bool.true Bool.true (ec47247_6126_1_2723 P ec47247_6126_1_2529 ec47247_6126_1_2658 Bool.true Bool.false (ec47247_6126_1_3991 P (ec47247_6126_1_3911 P (ec47247_6126_1_3881 P (ec47247_6126_1_2721 P ec47247_6126_1_2049 Bool.true (nat_lit 19) (ec47247_6126_1_3828 P (ec47247_6126_1_4007 P h)))))) (ec47247_6126_1_3988 P)) (ec47247_6126_1_2723 P ec47247_6126_1_2655 ec47247_6126_1_2604 Bool.true Bool.true (ec47247_6126_1_3951 P (ec47247_6126_1_3720 P (ec47247_6126_1_2723 P ec47247_6126_1_2095 ec47247_6126_1_2285 Bool.true Bool.false (ec47247_6126_1_2721 P ec47247_6126_1_2080 Bool.true (nat_lit 1638399) (ec47247_6126_1_3793 P (ec47247_6126_1_4003 P h))) (ec47247_6126_1_3808 P)))) (ec47247_6126_1_3983 P (ec47247_6126_1_2723 P ec47247_6126_1_2192 ec47247_6126_1_2320 Bool.false Bool.true (ec47247_6126_1_2721 P ec47247_6126_1_2183 Bool.false (nat_lit 1638399) (ec47247_6126_1_3922 P (ec47247_6126_1_4004 P h))) (ec47247_6126_1_2723 P ec47247_6126_1_2029 ec47247_6126_1_2085 Bool.true Bool.true (ec47247_6126_1_2721 P ec47247_6126_1_2011 Bool.true (nat_lit 14) (ec47247_6126_1_3855 P h_1)) (ec47247_6126_1_2721 P ec47247_6126_1_2063 Bool.true (nat_lit 14) (ec47247_6126_1_3802 P (ec47247_6126_1_4006 P h)))))))))))))))))) (ec47247_6126_1_2111 P)

omit hL in
theorem ec47247_6126_1_4009 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (ec47247_6126_1_14 (ec47247_6126_1_2073 P) (ec47247_6126_1_1193 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (ec47247_6126_1_14 (ec47247_6126_1_2073 P) (ec47247_6126_1_1193 P))) ↦ ec47247_6126_1_3997 P fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec47247_6126_1_1497 P) (ec47247_6126_1_1193 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) (Nat.add ec47247_6126_1_2662 ec47247_6126_1_2707) (ec47247_6126_1_2626 P ec47247_6126_1_2662 ec47247_6126_1_2707 Bool.true Bool.true (ec47247_6126_1_2626 P ec47247_6126_1_2488 ec47247_6126_1_2491 Bool.true Bool.false (ec47247_6126_1_2626 P ec47247_6126_1_2278 ec47247_6126_1_2296 Bool.true Bool.false (ec47247_6126_1_2626 P ec47247_6126_1_2188 ec47247_6126_1_1264 Bool.false Bool.true (ec47247_6126_1_2624 P ec47247_6126_1_2175 Bool.false (nat_lit 19660799) (ec47247_6126_1_3654 P (ec47247_6126_1_96 (nat_lit 2) (nat_lit 0) (ec47247_6126_1_1455 P) (ec47247_6126_1_1193 P) (ec47247_6126_1_4008 P h h_1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec47247_6126_1_1497 P) (ec47247_6126_1_1193 P) h_1)))) (ec47247_6126_1_3343 P)) (ec47247_6126_1_3798 P)) (ec47247_6126_1_3931 P)) (ec47247_6126_1_3949 P (ec47247_6126_1_3929 P (ec47247_6126_1_2626 P ec47247_6126_1_2179 ec47247_6126_1_2127 Bool.false Bool.false (ec47247_6126_1_2624 P ec47247_6126_1_2171 Bool.false (nat_lit 19660799) (ec47247_6126_1_3667 P (ec47247_6126_1_1333 P (ec47247_6126_1_691 P) (ec47247_6126_1_2108 P) (ec47247_6126_1_3689 P (ec47247_6126_1_2679 P ec47247_6126_1_2687 ec47247_6126_1_2705 Bool.true Bool.true (ec47247_6126_1_2679 P ec47247_6126_1_2452 ec47247_6126_1_2555 Bool.true Bool.false (ec47247_6126_1_3987 P (ec47247_6126_1_3678 P (ec47247_6126_1_2680 P ec47247_6126_1_2005 Bool.true (nat_lit 2) (ec47247_6126_1_3536 P (ec47247_6126_1_4007 P h))))) (ec47247_6126_1_3946 P)) (ec47247_6126_1_3959 P (ec47247_6126_1_3947 P (ec47247_6126_1_3897 P (ec47247_6126_1_2679 P ec47247_6126_1_1981 ec47247_6126_1_1997 Bool.true Bool.true (ec47247_6126_1_3621 P h_1) (ec47247_6126_1_3558 P (ec47247_6126_1_4006 P h))))))))))) (ec47247_6126_1_2624 P ec47247_6126_1_2119 Bool.false (nat_lit 19660799) (ec47247_6126_1_3785 P (ec47247_6126_1_1460 P (ec47247_6126_1_4008 P h h_1)))))))) (@Eq.refl.{1} Bool Bool.true)

omit hL in
theorem ec47247_6126_1_4010 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), ec47247_6126_1_14 (ec47247_6126_1_2073 P) (ec47247_6126_1_1193 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Classical.byContradiction (ec47247_6126_1_14 (ec47247_6126_1_2073 P) (ec47247_6126_1_1193 P)) (ec47247_6126_1_4009 P)

omit hL in
theorem ec47247_6126_1_4011 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 380) (@instOfNatAtLeastTwo.{0} Real (nat_lit 380) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 379) (instOfNatNat (nat_lit 379))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 378) (instOfNatNat (nat_lit 378)))))))) x → @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 380) (@instOfNatAtLeastTwo.{0} Real (nat_lit 380) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 379) (instOfNatNat (nat_lit 379))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 378) (instOfNatNat (nat_lit 378)))))))) y → @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec47247_6126_1_754 P) (ec47247_6126_1_1138 P (ec47247_6126_1_1359 P x) y) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (hx : @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 380) (@instOfNatAtLeastTwo.{0} Real (nat_lit 380) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 379) (instOfNatNat (nat_lit 379))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 378) (instOfNatNat (nat_lit 378)))))))) x) (hy : @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 380) (@instOfNatAtLeastTwo.{0} Real (nat_lit 380) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 379) (instOfNatNat (nat_lit 379))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 378) (instOfNatNat (nat_lit 378)))))))) y) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Tiny.mono (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec47247_6126_1_1138 P (ec47247_6126_1_1359 P x) y) (ec47247_6126_1_754 P) (ec47247_6126_1_239 (ec47247_6126_1_513 P (ec47247_6126_1_1323 P)) (ec47247_6126_1_738 P)) (@OAI.NumberTheory.ABC.Effective.Fold.Tiny.mul (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec47247_6126_1_1359 P x) y (ec47247_6126_1_738 P) (ec47247_6126_1_1323 P) (@OAI.NumberTheory.ABC.Effective.Fold.Tiny.inv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec47247_6126_1_738 P) x (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.s_ne_zero P) hx (@LT.lt.le.{0} Real Real.instPreorder (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_738 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span_pos P ec47247_6126_1_694))) hy) (ec47247_6126_1_4010 P)

omit hL in
theorem ec47247_6126_1_4012 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 380) (@instOfNatAtLeastTwo.{0} Real (nat_lit 380) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 379) (instOfNatNat (nat_lit 379))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 378) (instOfNatNat (nat_lit 378)))))))) x → @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 380) (@instOfNatAtLeastTwo.{0} Real (nat_lit 380) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 379) (instOfNatNat (nat_lit 379))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 378) (instOfNatNat (nat_lit 378)))))))) y → @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec47247_6126_1_86 P j)) (ec47247_6126_1_1611 P x y)) (@OfNat.ofNat.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (nat_lit 1) (@One.toOfNat1.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instOne.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec47247_6126_1_86 P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) → @Membership.mem.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (Set.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) (@Set.instMembership.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) (@HPow.hPow.{0, 0, 0} (Set.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) Nat (Set.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) (@instHPow.{0, 0} (Set.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) Nat (@Set.NPow.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instOne.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (OAI.NumberTheory.ABC.Effective.Fold.alphabet (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec47247_6126_1_86 P j) (ec47247_6126_1_754 P)) (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ec47247_6126_1_1611 P x y) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (hx : @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 380) (@instOfNatAtLeastTwo.{0} Real (nat_lit 380) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 379) (instOfNatNat (nat_lit 379))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 378) (instOfNatNat (nat_lit 378)))))))) x) (hy : @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 380) (@instOfNatAtLeastTwo.{0} Real (nat_lit 380) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 379) (instOfNatNat (nat_lit 379))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 378) (instOfNatNat (nat_lit 378)))))))) y) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Tiny.word (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec47247_6126_1_86 P j) (ec47247_6126_1_754 P) (ec47247_6126_1_1611 P x y) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.s_ne_zero P) (ec47247_6126_1_4011 P x y hx hy)

omit hL in
theorem ec47247_6126_1_4013 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 380) (@instOfNatAtLeastTwo.{0} Real (nat_lit 380) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 379) (instOfNatNat (nat_lit 379))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 378) (instOfNatNat (nat_lit 378)))))))) x → @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 380) (@instOfNatAtLeastTwo.{0} Real (nat_lit 380) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 379) (instOfNatNat (nat_lit 379))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 378) (instOfNatNat (nat_lit 378)))))))) y → @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))
    (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
    (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))))
    (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat
    (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)
    (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat
    (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)) x) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat
    (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0}
    (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)
    (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)
    (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat
    (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)) y) → @Membership.mem.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0}
    (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (Set.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) (@Set.instMembership.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) (@HPow.hPow.{0, 0, 0} (Set.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) Nat (Set.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) (@instHPow.{0, 0} (Set.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)) Nat (@Set.NPow.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instOne.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (OAI.NumberTheory.ABC.Effective.Fold.alphabet
    (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec47247_6126_1_86 P j) (ec47247_6126_1_754 P)) (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ec47247_6126_1_1611 P x y) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (hx : @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 380) (@instOfNatAtLeastTwo.{0} Real (nat_lit 380) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 379) (instOfNatNat (nat_lit 379))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 378) (instOfNatNat (nat_lit 378)))))))) x) (hy : @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 380) (@instOfNatAtLeastTwo.{0} Real (nat_lit 380) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 379) (instOfNatNat (nat_lit 379))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 378) (instOfNatNat (nat_lit 378)))))))) y) (hxy : @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)) x) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)) y)) ↦ ec47247_6126_1_4012 P j x y hx hy (ec47247_6126_1_3581 P j x y hxy)

omit hL in
theorem ec47247_6126_1_4014 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L → ∀ (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) j (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → ∀ (x y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P
    (@OfNat.ofNat.{0} Real (nat_lit 380) (@instOfNatAtLeastTwo.{0} Real (nat_lit 380) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 379) (instOfNatNat (nat_lit 379))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 378) (instOfNatNat (nat_lit 378)))))))) x → @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 380) (@instOfNatAtLeastTwo.{0} Real (nat_lit 380) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 379) (instOfNatNat (nat_lit 379))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 378) (instOfNatNat (nat_lit 378)))))))) y → @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)
    (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)
    (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)
    (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat
    (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat
    (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))
    (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)) x) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)
    (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)
    (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing
    (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
    (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0}
    (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)) y) → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.IdentityTransport P (Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_6126_1_1041 P) A)) (ec47247_6126_1_1814 P C L A) C j (ec47247_6126_1_1849 P C L A) (fun (i : Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C
    (ec47247_6126_1_1041 P) A)) ↦ @HMul.hMul.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@instHMul.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (ec47247_6126_1_1849 P C L A i) (ec47247_6126_1_1611 P x y)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (ec47247_6126_1_9 P)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec47247_6126_1_2110 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (ec47247_6126_1_1413 P)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (hL : @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298)))))))) L) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hj : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) j (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (x y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (hx : @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)
    (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 380) (@instOfNatAtLeastTwo.{0} Real (nat_lit 380) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 379) (instOfNatNat (nat_lit 379))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 378) (instOfNatNat (nat_lit 378)))))))) x) (hy : @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 380) (@instOfNatAtLeastTwo.{0} Real (nat_lit 380) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 379) (instOfNatNat (nat_lit 379))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 378) (instOfNatNat (nat_lit 378)))))))) y) (hxy : @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@DFunLike.coe.{1, 1, 1}
    (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod
    (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))
    (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)
    (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)
    (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)
    (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)) x) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)
    (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)
    (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing
    (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
    (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0}
    (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)) y)) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.word_p0 P C (Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_6126_1_1041 P) A)) (ec47247_6126_1_1814 P C L A) (ec47247_6126_1_2110 P) (ec47247_6126_1_1413 P) j (OAI.NumberTheory.ABC.Effective.Fold.alphabet (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec47247_6126_1_86 P j) (ec47247_6126_1_754 P)) (ec47247_6126_1_1849 P C L A) (ec47247_6126_1_1611 P x y) (ec47247_6126_1_9 P) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.letter_p0 P C L hL A j hj) (ec47247_6126_1_4013 P j x y hx hy hxy)

end

@[reducible] noncomputable def ec47247_6950_1_510 :
    Nat :=
  ec47247_6950_1_466 ec47247_6950_1_68

@[reducible] noncomputable def ec47247_6950_1_588 :
    Nat :=
  ec47247_6950_1_464 ec47247_6950_1_343

@[reducible] noncomputable def ec47247_6950_1_606 :
    Nat :=
  ec47247_6950_1_464 ec47247_6950_1_371

@[reducible] noncomputable def ec47247_6950_1_622 :
    Nat :=
  ec47247_6950_1_464 ec47247_6950_1_395

@[reducible] noncomputable def ec47247_6950_1_626 :
    Nat :=
  ec47247_6950_1_466 ec47247_6950_1_395

@[reducible] noncomputable def ec47247_6950_1_772 :
    Nat :=
  Nat.add ec47247_6950_1_576 ec47247_6950_1_549

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


