-- Prove2me | Definitions.hex_2a.hex_18.Def_OAIQ844VE561
-- name    : OAIQ844VE561
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T06:32:14.548254+00:00
-- url     : https://prove2.me/theorems/2a18d5c5-5e74-55b1-ab63-dbf6752ff521
-- title:
--   Definitions bundle OAIQ844VE561 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 588 declarations of OpenAI's Lean: 220 definitions and 368 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1004`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1019`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1032`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1044`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1058`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1068`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1097`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1192`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1202`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1212`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1215`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1239`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1273`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1278`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1402`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1436`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1459`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_484`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_593`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_854`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_872`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_885`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_897`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_207`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2864_1_101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2864_1_1010`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2864_1_1014`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2864_1_1017`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2864_1_1034`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2864_1_1036`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2864_1_1041`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2864_1_1042`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2864_1_1056`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2864_1_1062`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2864_1_1066`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2864_1_1067`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2864_1_1072`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2864_1_1076`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2864_1_1077` and 180 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ElementaryTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ElementaryTransport.lean), [`EffectiveVojta_Obstruction_TransportSchedule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportSchedule.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE539`, `OAIQ844VE541`, `OAIQ844VE543`, `OAIQ844VE544`, `OAIQ844VE545`, `OAIQ844VE546`, `OAIQ844VE547`, `OAIQ844VE548`, `OAIQ844VE549`, `OAIQ844VE552` and `OAIQ844VE553` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE567`.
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
import Definitions.hex_b2.hex_da.Def_OAIQ844VE539
import Definitions.hex_e2.hex_60.Def_OAIQ844VE541
import Definitions.hex_b5.hex_1f.Def_OAIQ844VE543
import Definitions.hex_0f.hex_0c.Def_OAIQ844VE544
import Definitions.hex_4e.hex_9a.Def_OAIQ844VE545
import Definitions.hex_de.hex_27.Def_OAIQ844VE546
import Definitions.hex_a2.hex_4c.Def_OAIQ844VE547
import Definitions.hex_c2.hex_c7.Def_OAIQ844VE548
import Definitions.hex_9a.hex_b5.Def_OAIQ844VE549
import Definitions.hex_4b.hex_45.Def_OAIQ844VE552
import Definitions.hex_9b.hex_45.Def_OAIQ844VE553

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ElementaryTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

@[reducible] noncomputable def ec82752_1634_1_484 :
    Nat :=
  Nat.mul (nat_lit 4) ec82752_1634_1_455

@[reducible] noncomputable def ec82752_1634_1_593 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec82752_1634_1_577

@[reducible] noncomputable def ec82752_1634_1_854 :
    Nat :=
  Nat.add ec82752_1634_1_484 ec82752_1634_1_485

@[reducible] noncomputable def ec82752_1634_1_872 :
    Nat :=
  Nat.add ec82752_1634_1_490 ec82752_1634_1_509

@[reducible] noncomputable def ec82752_1634_1_885 :
    Nat :=
  ec82752_1634_1_35 ec82752_1634_1_854

@[reducible] noncomputable def ec82752_1634_1_897 :
    Nat :=
  ec82752_1634_1_47 ec82752_1634_1_872

@[reducible] noncomputable def ec82752_1634_1_1004 :
    Nat :=
  Nat.add ec82752_1634_1_513 ec82752_1634_1_707

theorem ec82752_1634_1_1016 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec82752_1634_1_573 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec82752_1634_1_573 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec82752_1634_1_59 P) (ec82752_1634_1_580 P)

@[reducible] noncomputable def ec82752_1634_1_1019 :
    Nat :=
  ec82752_1634_1_47 ec82752_1634_1_1004

theorem ec82752_1634_1_1020 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec82752_1634_1_573 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec82752_1634_1_580 P) (ec82752_1634_1_59 P)

@[reducible] noncomputable def ec82752_1634_1_1032 :
    Nat :=
  Nat.add ec82752_1634_1_593 ec82752_1634_1_710

@[reducible] noncomputable def ec82752_1634_1_1044 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 189038591998)) ec82752_1634_1_1032

@[reducible] noncomputable def ec82752_1634_1_1058 :
    Nat :=
  Nat.add ec82752_1634_1_705 ec82752_1634_1_721

@[reducible] noncomputable def ec82752_1634_1_1068 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 189038591999)) ec82752_1634_1_1058

@[reducible] noncomputable def ec82752_1634_1_1097 :
    Nat :=
  Nat.add ec82752_1634_1_890 ec82752_1634_1_703

@[reducible] noncomputable def ec82752_1634_1_1148 :
    Nat :=
  Nat.add ec82752_1634_1_885 ec82752_1634_1_830

theorem ec82752_1634_1_1186 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_466 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec82752_1634_1_505 P).1 (ec82752_1634_1_460 P).1 (ec82752_1634_1_1020 P)

@[reducible] noncomputable def ec82752_1634_1_1192 :
    Nat :=
  Nat.add ec82752_1634_1_658 ec82752_1634_1_1068

@[reducible] noncomputable def ec82752_1634_1_1202 :
    Nat :=
  Nat.add ec82752_1634_1_897 ec82752_1634_1_1019

@[reducible] noncomputable def ec82752_1634_1_1212 :
    Nat :=
  Nat.add ec82752_1634_1_1097 ec82752_1634_1_652

@[reducible] noncomputable def ec82752_1634_1_1215 :
    Nat :=
  ec82752_1634_1_34 ec82752_1634_1_1212

theorem ec82752_1634_1_1224 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_633 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec82752_1634_1_695 P).1 (ec82752_1634_1_630 P).1 (ec82752_1634_1_1020 P)

theorem ec82752_1634_1_1225 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_622 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec82752_1634_1_690 P).1 (ec82752_1634_1_620 P).1 (ec82752_1634_1_1020 P)

theorem ec82752_1634_1_1228 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_466 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec82752_1634_1_466 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec82752_1634_1_505 P).2.2.2.2.2.2.2.2.2.2.1 (ec82752_1634_1_1186 P)

@[reducible] noncomputable def ec82752_1634_1_1239 :
    Nat :=
  Nat.add ec82752_1634_1_966 ec82752_1634_1_1148

theorem ec82752_1634_1_1259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_622 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec82752_1634_1_622 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec82752_1634_1_690 P).2.2.2.2.2.2.2.2.2.2.1 (ec82752_1634_1_1225 P)

theorem ec82752_1634_1_1260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_1634_1_633 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec82752_1634_1_633 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec82752_1634_1_695 P).2.2.2.2.2.2.2.2.2.2.1 (ec82752_1634_1_1224 P)

@[reducible] noncomputable def ec82752_1634_1_1273 :
    Nat :=
  Nat.add ec82752_1634_1_1048 ec82752_1634_1_1192

@[reducible] noncomputable def ec82752_1634_1_1278 :
    Nat :=
  Nat.add ec82752_1634_1_1044 ec82752_1634_1_1215

theorem ec82752_1634_1_1291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec82752_1634_1_759 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_1634_1_759 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec82752_1634_1_759 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec82752_1634_1_759 P) (ec82752_1634_1_1224 P))

@[reducible] noncomputable def ec82752_1634_1_1402 :
    Nat :=
  Nat.add ec82752_1634_1_1302 ec82752_1634_1_1278

theorem ec82752_1634_1_1432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1420 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec82752_1634_1_124) ec82752_1634_1_577 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1420 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec82752_1634_1_124)) (Nat.mul n ec82752_1634_1_577) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1424 P ec82752_1634_1_124 ec82752_1634_1_577

@[reducible] noncomputable def ec82752_1634_1_1436 :
    Nat :=
  Nat.add ec82752_1634_1_1273 ec82752_1634_1_1357

@[reducible] noncomputable def ec82752_1634_1_1459 :
    Nat :=
  Nat.add ec82752_1634_1_1325 ec82752_1634_1_1402

theorem ec82752_1634_1_1553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1420 P) (ec82752_1634_1_447 P) ec82752_1634_1_710 → @LT.lt.{0} Real Real.instLT ec82752_1634_1_165 (ec82752_1634_1_447 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_593 ec82752_1634_1_710) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1425 P ec82752_1634_1_165 (ec82752_1634_1_447 P) ec82752_1634_1_593 ec82752_1634_1_710 (ec82752_1634_1_1432 P (nat_lit 18446744073709551616) (ec82752_1634_1_1538 P))

theorem ec82752_1634_1_1554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1420 P) ec82752_1634_1_477 ec82752_1634_1_701 → @LT.lt.{0} Real Real.instLT ec82752_1634_1_186 ec82752_1634_1_477 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_614 ec82752_1634_1_701) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1425 P ec82752_1634_1_186 ec82752_1634_1_477 ec82752_1634_1_614 ec82752_1634_1_701 (ec82752_1634_1_1432 P (nat_lit 69) (ec82752_1634_1_1538 P))

theorem ec82752_1634_1_1566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_772 ec82752_1634_1_1057) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1562 P (ec82752_1634_1_1260 P)

theorem ec82752_1634_1_1581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1420 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_1634_1_797 P) ec82752_1634_1_491)) (Nat.add ec82752_1634_1_890 ec82752_1634_1_703) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1427 P (ec82752_1634_1_797 P) ec82752_1634_1_491 ec82752_1634_1_890 ec82752_1634_1_703 (ec82752_1634_1_1419 P ec82752_1634_1_487 (ec82752_1634_1_797 P) (ec82752_1634_1_1335 P) (ec82752_1634_1_1475 P)) (ec82752_1634_1_1424 P ec82752_1634_1_456 ec82752_1634_1_668 (nat_lit 1) (ec82752_1634_1_1419 P ec82752_1634_1_158 ec82752_1634_1_456 (ec82752_1634_1_991 P) (ec82752_1634_1_1531 P)))

theorem ec82752_1634_1_1586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.mul (Nat.succ (nat_lit 49)) ec82752_1634_1_1201) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1377 P ec82752_1634_1_1201 Bool.false (nat_lit 49) (ec82752_1634_1_1566 P)

theorem ec82752_1634_1_1589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) ec82752_1634_1_1068 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_658 ec82752_1634_1_1068) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1428 P ec82752_1634_1_658 ec82752_1634_1_1068 Bool.true Bool.false (ec82752_1634_1_1567 P)

theorem ec82752_1634_1_1597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1420 P) (ec82752_1634_1_131 P) ec82752_1634_1_652 → @LE.le.{0} Real Real.instLE (ec82752_1634_1_1027 P) (ec82752_1634_1_131 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_1097 ec82752_1634_1_652) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1423 P (ec82752_1634_1_1027 P) (ec82752_1634_1_131 P) ec82752_1634_1_1097 ec82752_1634_1_652 (ec82752_1634_1_1581 P)

theorem ec82752_1634_1_1600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) ec82752_1634_1_1029 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_1210 ec82752_1634_1_1029) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1376 P ec82752_1634_1_1210 ec82752_1634_1_1029 Bool.false Bool.true (ec82752_1634_1_1586 P)

theorem ec82752_1634_1_1638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec82752_1634_1_447 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_705 ec82752_1634_1_721) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1423 P (ec82752_1634_1_447 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_1634_1_705 ec82752_1634_1_721 (ec82752_1634_1_1419 P ec82752_1634_1_241 (ec82752_1634_1_447 P) (ec82752_1634_1_1108 P) (ec82752_1634_1_1525 P)) (ec82752_1634_1_1524 P)

theorem ec82752_1634_1_1640 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_705 ec82752_1634_1_721) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1638 P (ec82752_1634_1_60 P)

theorem ec82752_1634_1_1650 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.mul (Nat.succ (nat_lit 189038591999)) ec82752_1634_1_1058) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1426 P ec82752_1634_1_1058 Bool.false (nat_lit 189038591999) (ec82752_1634_1_1640 P)

theorem ec82752_1634_1_1690 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_1026 ec82752_1634_1_575) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1687 P (ec82752_1634_1_1228 P)

theorem ec82752_1634_1_1695 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_1634_1_165 (ec82752_1634_1_447 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_593 ec82752_1634_1_710) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1553 P (ec82752_1634_1_1530 P)

theorem ec82752_1634_1_1698 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.mul (Nat.succ (nat_lit 49)) ec82752_1634_1_1153) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1386 P ec82752_1634_1_1153 Bool.false (nat_lit 49) (ec82752_1634_1_1690 P)

theorem ec82752_1634_1_1705 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) ec82752_1634_1_1280 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_1165 ec82752_1634_1_1280) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1389 P ec82752_1634_1_1165 ec82752_1634_1_1280 Bool.false Bool.true (ec82752_1634_1_1698 P)

theorem ec82752_1634_1_1708 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_1000 ec82752_1634_1_533) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1704 P (ec82752_1634_1_1228 P)

theorem ec82752_1634_1_1713 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_1634_1_186 ec82752_1634_1_477 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_614 ec82752_1634_1_701) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1554 P (ec82752_1634_1_1422 P ec82752_1634_1_456 ec82752_1634_1_666 (nat_lit 100) (ec82752_1634_1_1421 P ec82752_1634_1_158 ec82752_1634_1_456 (ec82752_1634_1_991 P) (ec82752_1634_1_1531 P)))

theorem ec82752_1634_1_1714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_614 ec82752_1634_1_701) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1713 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec82752_1634_1_1716 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.mul (Nat.succ (nat_lit 49)) ec82752_1634_1_1107) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1377 P ec82752_1634_1_1107 Bool.false (nat_lit 49) (ec82752_1634_1_1708 P)

theorem ec82752_1634_1_1717 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.mul (Nat.succ (nat_lit 196607)) ec82752_1634_1_1034) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1426 P ec82752_1634_1_1034 Bool.true (nat_lit 196607) (ec82752_1634_1_1714 P)

theorem ec82752_1634_1_1719 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) ec82752_1634_1_1275 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_1123 ec82752_1634_1_1275) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1376 P ec82752_1634_1_1123 ec82752_1634_1_1275 Bool.false Bool.true (ec82752_1634_1_1716 P)

theorem ec82752_1634_1_1722 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) ec82752_1634_1_1192 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_1048 ec82752_1634_1_1192) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1428 P ec82752_1634_1_1048 ec82752_1634_1_1192 Bool.true Bool.true (ec82752_1634_1_1717 P)

theorem ec82752_1634_1_1724 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec82752_1634_1_1027 P) (ec82752_1634_1_131 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_1097 ec82752_1634_1_652) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1597 P (ec82752_1634_1_1421 P ec82752_1634_1_96 (ec82752_1634_1_131 P) (ec82752_1634_1_856 P) (ec82752_1634_1_1534 P))

theorem ec82752_1634_1_1731 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_529 ec82752_1634_1_996) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1729 P (ec82752_1634_1_1259 P)

theorem ec82752_1634_1_1738 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.mul (Nat.succ (nat_lit 99)) ec82752_1634_1_1105) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1410 P ec82752_1634_1_1105 Bool.false (nat_lit 99) (ec82752_1634_1_1731 P)

theorem ec82752_1634_1_1742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_887 ec82752_1634_1_731) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1740 P C f A j (ec82752_1634_1_1016 P)

theorem ec82752_1634_1_1756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.mul (Nat.succ (nat_lit 6553599)) ec82752_1634_1_1104) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1447 P C f A j ec82752_1634_1_1104 Bool.false (nat_lit 6553599) (ec82752_1634_1_1742 P C f A j)

theorem ec82752_1634_1_1778 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_1065 ec82752_1634_1_1244) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1680 P (ec82752_1634_1_1426 P ec82752_1634_1_1238 Bool.false (nat_lit 19660799) (ec82752_1634_1_1429 P (ec82752_1634_1_720 P) (ec82752_1634_1_797 P) ec82752_1634_1_1171 ec82752_1634_1_888 (ec82752_1634_1_1427 P (ec82752_1634_1_660 P) (ec82752_1634_1_70 P) ec82752_1634_1_908 ec82752_1634_1_869 (ec82752_1634_1_1419 P ec82752_1634_1_516 (ec82752_1634_1_660 P) (ec82752_1634_1_1361 P) (ec82752_1634_1_1417 P)) (ec82752_1634_1_1419 P ec82752_1634_1_465 (ec82752_1634_1_70 P) (ec82752_1634_1_1327 P) (ec82752_1634_1_1487 P))) (ec82752_1634_1_1421 P ec82752_1634_1_487 (ec82752_1634_1_797 P) (ec82752_1634_1_1335 P) (ec82752_1634_1_1475 P)) (ec82752_1634_1_1259 P)))

theorem ec82752_1634_1_1781 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_658 ec82752_1634_1_1068) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1589 P (ec82752_1634_1_1650 P)

theorem ec82752_1634_1_1783 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) ec82752_1634_1_1278 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_1302 ec82752_1634_1_1278) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1428 P ec82752_1634_1_1302 ec82752_1634_1_1278 Bool.false Bool.true (ec82752_1634_1_1778 P)

theorem ec82752_1634_1_1803 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_1157 ec82752_1634_1_1187) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1428 P ec82752_1634_1_1157 ec82752_1634_1_1187 Bool.false Bool.true (ec82752_1634_1_1426 P ec82752_1634_1_1136 Bool.false (nat_lit 19660799) (ec82752_1634_1_1423 P (ec82752_1634_1_617 P) (ec82752_1634_1_70 P) ec82752_1634_1_839 ec82752_1634_1_877 (ec82752_1634_1_1419 P ec82752_1634_1_407 (ec82752_1634_1_617 P) (ec82752_1634_1_1276 P) (ec82752_1634_1_1503 P)) (ec82752_1634_1_1421 P ec82752_1634_1_465 (ec82752_1634_1_70 P) (ec82752_1634_1_1327 P) (ec82752_1634_1_1487 P)) (ec82752_1634_1_1016 P))) (ec82752_1634_1_1770 P)

theorem ec82752_1634_1_1806 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1082 ec82752_1634_1_768) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1805 P C f A j (ec82752_1634_1_1260 P)

theorem ec82752_1634_1_1809 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.mul (Nat.succ (nat_lit 6553599)) ec82752_1634_1_1216) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1447 P C f A j ec82752_1634_1_1216 Bool.false (nat_lit 6553599) (ec82752_1634_1_1806 P C f A j)

theorem ec82752_1634_1_1810 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) ec82752_1634_1_1199 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1219 ec82752_1634_1_1199) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1448 P C f A j ec82752_1634_1_1219 ec82752_1634_1_1199 Bool.false Bool.true (ec82752_1634_1_1809 P C f A j)

theorem ec82752_1634_1_1812 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1168 ec82752_1634_1_1122) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1755 P C f A j (ec82752_1634_1_1756 P C f A j)

theorem ec82752_1634_1_1815 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_783 ec82752_1634_1_1043) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1814 P C f A j (ec82752_1634_1_1291 P)

theorem ec82752_1634_1_1818 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.mul (Nat.succ (nat_lit 99)) ec82752_1634_1_1190) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1447 P C f A j ec82752_1634_1_1190 Bool.true (nat_lit 99) (ec82752_1634_1_1815 P C f A j)

theorem ec82752_1634_1_1820 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_1048 ec82752_1634_1_1192) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1722 P (ec82752_1634_1_1781 P)

theorem ec82752_1634_1_1822 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) ec82752_1634_1_1357 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_1273 ec82752_1634_1_1357) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1428 P ec82752_1634_1_1273 ec82752_1634_1_1357 Bool.true Bool.false (ec82752_1634_1_1820 P)

theorem ec82752_1634_1_1826 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_593 ec82752_1634_1_710) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1695 P (ec82752_1634_1_1799 P)

theorem ec82752_1634_1_1827 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.mul (Nat.succ (nat_lit 189038591998)) ec82752_1634_1_1032) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1426 P ec82752_1634_1_1032 Bool.true (nat_lit 189038591998) (ec82752_1634_1_1826 P)

theorem ec82752_1634_1_1828 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) ec82752_1634_1_1215 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_1044 ec82752_1634_1_1215) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1428 P ec82752_1634_1_1044 ec82752_1634_1_1215 Bool.true Bool.false (ec82752_1634_1_1827 P)

theorem ec82752_1634_1_1829 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_1056 ec82752_1634_1_1290) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1707 P (ec82752_1634_1_1803 P)

theorem ec82752_1634_1_1831 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) ec82752_1634_1_1402 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_1325 ec82752_1634_1_1402) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1428 P ec82752_1634_1_1325 ec82752_1634_1_1402 Bool.true Bool.true (ec82752_1634_1_1829 P)

theorem ec82752_1634_1_1834 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_1218 ec82752_1634_1_1047) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1389 P ec82752_1634_1_1218 ec82752_1634_1_1047 Bool.false Bool.true (ec82752_1634_1_1386 P ec82752_1634_1_1214 Bool.false (nat_lit 49) (ec82752_1634_1_1378 P (ec82752_1634_1_797 P) (ec82752_1634_1_720 P) ec82752_1634_1_801 ec82752_1634_1_1070 (ec82752_1634_1_1373 P ec82752_1634_1_427 (ec82752_1634_1_797 P) (ec82752_1634_1_1314 P) (ec82752_1634_1_1469 P)) (ec82752_1634_1_1388 P (ec82752_1634_1_660 P) (ec82752_1634_1_70 P) ec82752_1634_1_834 ec82752_1634_1_682 (ec82752_1634_1_1364 P ec82752_1634_1_464 (ec82752_1634_1_660 P) (ec82752_1634_1_1337 P) (ec82752_1634_1_1363 P)) (ec82752_1634_1_1364 P ec82752_1634_1_276 (ec82752_1634_1_70 P) (ec82752_1634_1_1232 P) (ec82752_1634_1_1502 P))) (ec82752_1634_1_1259 P))) (ec82752_1634_1_1813 P)

theorem ec82752_1634_1_1835 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_1210 ec82752_1634_1_1029) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1600 P (ec82752_1634_1_1817 P)

theorem ec82752_1634_1_1841 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_1165 ec82752_1634_1_1280) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1705 P (ec82752_1634_1_1834 P)

theorem ec82752_1634_1_1842 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_1123 ec82752_1634_1_1275) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1719 P (ec82752_1634_1_1835 P)

theorem ec82752_1634_1_1843 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1289 ec82752_1634_1_1277) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1808 P C f A j (ec82752_1634_1_1812 P C f A j)

theorem ec82752_1634_1_1844 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) ec82752_1634_1_1430 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1390 ec82752_1634_1_1430) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1448 P C f A j ec82752_1634_1_1390 ec82752_1634_1_1430 Bool.false Bool.true (ec82752_1634_1_1843 P C f A j)

theorem ec82752_1634_1_1845 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1219 ec82752_1634_1_1199) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1810 P C f A j (ec82752_1634_1_1818 P C f A j)

theorem ec82752_1634_1_1847 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) ec82752_1634_1_1305 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1307 ec82752_1634_1_1305) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1448 P C f A j ec82752_1634_1_1307 ec82752_1634_1_1305 Bool.true Bool.true (ec82752_1634_1_1845 P C f A j)

theorem ec82752_1634_1_1850 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_1265 ec82752_1634_1_1323) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1594 P (ec82752_1634_1_1842 P)

theorem ec82752_1634_1_1851 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_1230 ec82752_1634_1_1328) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1746 P (ec82752_1634_1_1841 P)

theorem ec82752_1634_1_1852 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_1273 ec82752_1634_1_1357) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1822 P (ec82752_1634_1_1823 P)

theorem ec82752_1634_1_1853 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) ec82752_1634_1_1459 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_1436 ec82752_1634_1_1459) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1428 P ec82752_1634_1_1436 ec82752_1634_1_1459 Bool.true Bool.true (ec82752_1634_1_1852 P)

theorem ec82752_1634_1_1855 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_1336 ec82752_1634_1_1415) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1833 P (ec82752_1634_1_1850 P)

theorem ec82752_1634_1_1856 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_1352 ec82752_1634_1_1413) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1825 P (ec82752_1634_1_1851 P)

theorem ec82752_1634_1_1859 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec82752_1634_1_1023 P) (ec82752_1634_1_627 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1664 P (ec82752_1634_1_1856 P)

theorem ec82752_1634_1_1860 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec82752_1634_1_1025 P) (ec82752_1634_1_627 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1683 P (ec82752_1634_1_1855 P)

theorem ec82752_1634_1_1861 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec82752_1634_1_590 P) (ec82752_1634_1_794 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec82752_1634_1_590 P) (ec82752_1634_1_794 P)) (ec82752_1634_1_627 P) (ec82752_1634_1_1023 P) (ec82752_1634_1_694 P (ec82752_1634_1_764 P) (ec82752_1634_1_1186 P)) (ec82752_1634_1_1859 P)

theorem ec82752_1634_1_1862 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec82752_1634_1_590 P) (ec82752_1634_1_799 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec82752_1634_1_590 P) (ec82752_1634_1_799 P)) (ec82752_1634_1_627 P) (ec82752_1634_1_1025 P) (ec82752_1634_1_694 P (ec82752_1634_1_759 P) (ec82752_1634_1_1186 P)) (ec82752_1634_1_1860 P)

theorem ec82752_1634_1_1863 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec82752_1634_1_794 P) (ec82752_1634_1_590 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_619 P (ec82752_1634_1_794 P) (ec82752_1634_1_1861 P)

theorem ec82752_1634_1_1864 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec82752_1634_1_799 P) (ec82752_1634_1_590 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_619 P (ec82752_1634_1_799 P) (ec82752_1634_1_1862 P)

theorem ec82752_1634_1_1865 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1342 P) (Nat.add ec82752_1634_1_484 ec82752_1634_1_485) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1345 P (ec82752_1634_1_794 P) (ec82752_1634_1_590 P) ec82752_1634_1_484 ec82752_1634_1_485 (ec82752_1634_1_1349 P (ec82752_1634_1_764 P) ec82752_1634_1_455 (nat_lit 4) (ec82752_1634_1_1340 P ec82752_1634_1_139 (ec82752_1634_1_764 P) (ec82752_1634_1_1194 P) (ec82752_1634_1_1478 P))) (ec82752_1634_1_1477 P) (ec82752_1634_1_1863 P)

theorem ec82752_1634_1_1866 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1342 P) (Nat.mul (Nat.succ (nat_lit 2)) ec82752_1634_1_854) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1351 P ec82752_1634_1_854 Bool.true (nat_lit 2) (ec82752_1634_1_1865 P)

theorem ec82752_1634_1_1867 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1342 P) (Nat.add ec82752_1634_1_457 ec82752_1634_1_485) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1345 P (ec82752_1634_1_799 P) (ec82752_1634_1_590 P) ec82752_1634_1_457 ec82752_1634_1_485 (ec82752_1634_1_1349 P (ec82752_1634_1_759 P) ec82752_1634_1_441 (nat_lit 4) (ec82752_1634_1_1340 P ec82752_1634_1_85 (ec82752_1634_1_759 P) (ec82752_1634_1_1031 P) (ec82752_1634_1_1483 P))) (ec82752_1634_1_1477 P) (ec82752_1634_1_1864 P)

theorem ec82752_1634_1_1868 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1342 P) ec82752_1634_1_830 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1342 P) (Nat.add ec82752_1634_1_885 ec82752_1634_1_830) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1347 P ec82752_1634_1_885 ec82752_1634_1_830 Bool.true Bool.true (ec82752_1634_1_1866 P)

theorem ec82752_1634_1_1869 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1342 P) (Nat.add ec82752_1634_1_885 ec82752_1634_1_830) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1868 P (ec82752_1634_1_1867 P)

theorem ec82752_1634_1_1870 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1342 P) (Nat.add ec82752_1634_1_966 ec82752_1634_1_1148) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1347 P ec82752_1634_1_966 ec82752_1634_1_1148 Bool.false Bool.true (ec82752_1634_1_1351 P ec82752_1634_1_915 Bool.false (nat_lit 3) (ec82752_1634_1_1346 P (ec82752_1634_1_898 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_1634_1_89 P) (ec82752_1634_1_764 P)) ec82752_1634_1_403 ec82752_1634_1_712 (ec82752_1634_1_1340 P ec82752_1634_1_1 (ec82752_1634_1_898 P) (ec82752_1634_1_248 P) (ec82752_1634_1_1489 P)) (ec82752_1634_1_1348 P (ec82752_1634_1_89 P) (ec82752_1634_1_764 P) ec82752_1634_1_376 ec82752_1634_1_463 (ec82752_1634_1_1343 P (nat_lit 1) (ec82752_1634_1_89 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 128)) (ec82752_1634_1_1494 P)) (ec82752_1634_1_1482 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec82752_1634_1_89 P) (ec82752_1634_1_764 P)))) (ec82752_1634_1_1869 P)

theorem ec82752_1634_1_1871 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (@LE.le.{0} Real Real.instLE (ec82752_1634_1_1167 P) (ec82752_1634_1_590 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (@LE.le.{0} Real Real.instLE (ec82752_1634_1_1167 P) (ec82752_1634_1_590 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 13948586106639804443008369164288) ec82752_1634_1_543 (ec82752_1634_1_1414 P) (Nat.add ec82752_1634_1_1436 ec82752_1634_1_1459) (ec82752_1634_1_1853 P (ec82752_1634_1_1831 P (ec82752_1634_1_1783 P (ec82752_1634_1_1828 P (ec82752_1634_1_1426 P ec82752_1634_1_1212 Bool.false (nat_lit 19660799) (ec82752_1634_1_1724 P (ec82752_1634_1_67 (nat_lit 1) (nat_lit 0) (ec82752_1634_1_764 P) (ec82752_1634_1_89 P) (ec82752_1634_1_1225 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 128) ec82752_1634_1_350 (ec82752_1634_1_1334 P) (Nat.add ec82752_1634_1_1202 ec82752_1634_1_1239) (ec82752_1634_1_791 P) (ec82752_1634_1_89 P) (Nat.mul (nat_lit 2) ec82752_1634_1_463) (ec82752_1634_1_372 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec82752_1634_1_1342 P) (ec82752_1634_1_764 P) ec82752_1634_1_463 (nat_lit 2) (ec82752_1634_1_1482 P)) (ec82752_1634_1_1340 P (nat_lit 1) (ec82752_1634_1_89 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 128)) (ec82752_1634_1_1494 P)) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec82752_1634_1_1347 P ec82752_1634_1_1202 ec82752_1634_1_1239 Bool.true Bool.true (ec82752_1634_1_1347 P ec82752_1634_1_897 ec82752_1634_1_1019 Bool.true Bool.false (ec82752_1634_1_1351 P ec82752_1634_1_872 Bool.true (nat_lit 3) (ec82752_1634_1_1345 P (ec82752_1634_1_590 P) (ec82752_1634_1_1167 P) ec82752_1634_1_490 ec82752_1634_1_509 (ec82752_1634_1_1340 P ec82752_1634_1_196 (ec82752_1634_1_590 P) (ec82752_1634_1_1252 P) (ec82752_1634_1_1467 P)) (ec82752_1634_1_1343 P ec82752_1634_1_266 (ec82752_1634_1_1167 P) (ec82752_1634_1_1284 P) (ec82752_1634_1_1344 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec82752_1634_1_1167 P) (ec82752_1634_1_590 P) h))) (ec82752_1634_1_1351 P ec82752_1634_1_1004 Bool.false (nat_lit 3) (ec82752_1634_1_1346 P (ec82752_1634_1_1167 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_1634_1_898 P) (ec82752_1634_1_759 P)) ec82752_1634_1_513 ec82752_1634_1_707 (ec82752_1634_1_1340 P ec82752_1634_1_266 (ec82752_1634_1_1167 P) (ec82752_1634_1_1284 P) (ec82752_1634_1_1344 P)) (ec82752_1634_1_1348 P (ec82752_1634_1_898 P) (ec82752_1634_1_759 P) ec82752_1634_1_402 ec82752_1634_1_437 (ec82752_1634_1_1343 P ec82752_1634_1_1 (ec82752_1634_1_898 P) (ec82752_1634_1_248 P) (ec82752_1634_1_1489 P)) (ec82752_1634_1_1343 P ec82752_1634_1_85 (ec82752_1634_1_759 P) (ec82752_1634_1_1031 P) (ec82752_1634_1_1483 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec82752_1634_1_898 P) (ec82752_1634_1_759 P))))) (ec82752_1634_1_1870 P)))))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec82752_1634_1_1872 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec82752_1634_1_1167 P) (ec82752_1634_1_590 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec82752_1634_1_1167 P) (ec82752_1634_1_590 P)) (ec82752_1634_1_1871 P)

theorem ec82752_1634_1_2008 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @Eq.{1} Prop (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1982 P C f A g k t j i) (ec82752_1634_1_1981 P C f A g k t j i)) (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1998 P C f A g k t j i) (ec82752_1634_1_1998 P C f A g k t j i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (hi : @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @ec82752_1634_1_1918 P i Prop (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1982 P C f A g k t j i)) (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1998 P C f A g k t j i)) (ec82752_1634_1_1981 P C f A g k t j i) (ec82752_1634_1_1998 P C f A g k t j i) (@ec82752_1634_1_1917 P i (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i) → Prop) (ec82752_1634_1_1982 P C f A g k t j i) (ec82752_1634_1_1998 P C f A g k t j i) (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i))) (@ec82752_1634_1_1985 P C f A g k t j i (ec82752_1634_1_2001 P C f A g k t j i) (ec82752_1634_1_1998 P C f A g k t j i) (@ec82752_1634_1_1985 P C f A g k t j i (ec82752_1634_1_1977 P i (ec82752_1634_1_1930 P C f A g k t j i)) (ec82752_1634_1_2001 P C f A g k t j i) (@ec82752_1634_1_1922 P i (ec82752_1634_1_1907 P C f A g k t j i) (ec82752_1634_1_1930 P C f A g k t j i) (ec82752_1634_1_1977 P i) (@ec82752_1634_1_187 P (ec82752_1634_1_1892 P g i) (ec82752_1634_1_1900 P g i) (ec82752_1634_1_1912 P C f A k t j i) (ec82752_1634_1_1921 P C f A k t j i) (@ec82752_1634_1_246 P (ec82752_1634_1_1878 P g i) (ec82752_1634_1_1890 P g i) (ec82752_1634_1_588 P) (ec82752_1634_1_1927 P g i hi)) (@ec82752_1634_1_129 P (ec82752_1634_1_1908 P C f A t j i) (ec82752_1634_1_1913 P C f A t j i) (ec82752_1634_1_1875 P k) (@ec82752_1634_1_33 (ec82752_1634_1_1880 P t i) (ec82752_1634_1_1906 P t i) (@ec82752_1634_1_75 (ec82752_1634_1_1879 P t i) (ec82752_1634_1_1904 P t i) ec82752_1634_1_144 (@ec82752_1634_1_1911 P i hi Int t (ec82752_1634_1_1904 P t i))) (ec82752_1634_1_1885 P C f A j))))) (ec82752_1634_1_2002 P i (ec82752_1634_1_1890 P g i) (ec82752_1634_1_1921 P C f A k t j i))) (@ec82752_1634_1_1918 P i (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1991 P g i) (ec82752_1634_1_1990 P g i) (ec82752_1634_1_1983 P C f A k t j i) (ec82752_1634_1_1975 P C f A k t j i) (@ec82752_1634_1_1917 P i (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1979 P g i) (ec82752_1634_1_1978 P g i) (ec82752_1634_1_1967 P i) (@OAI.NumberTheory.ABC.Effective.Fold.reduceHom_reduce (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_1873 P i) g)) (@ec82752_1634_1_1919 P i (ec82752_1634_1_1983 P C f A k t j i) (ec82752_1634_1_1915 P k i (ec82752_1634_1_1964 P C f A t j i)) (ec82752_1634_1_1975 P C f A k t j i) (ec82752_1634_1_1896 P k i (ec82752_1634_1_1913 P C f A t j i)) (@ec82752_1634_1_1929 P i (ec82752_1634_1_1964 P C f A t j i) (ec82752_1634_1_1973 P C f A t j i) (ec82752_1634_1_1915 P k i) (@Eq.trans.{1} (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1964 P C f A t j i) (ec82752_1634_1_1971 P t i (ec82752_1634_1_1960 P C f A j i)) (ec82752_1634_1_1973 P C f A t j i) (ec82752_1634_1_1934 P i (ec82752_1634_1_1904 P t i) (ec82752_1634_1_1885 P C f A j)) (@congrFun'.{1, 1} (ZMod (ec82752_1634_1_1884 P i)) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1971 P t i) (ec82752_1634_1_1970 P t i) (@ec82752_1634_1_1902 P i (ZMod (ec82752_1634_1_1884 P i) → ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1962 P t i) (ec82752_1634_1_1955 P t i) (ec82752_1634_1_1966 P i) (ZMod.intCast_mod t (ec82752_1634_1_1884 P i))) (ec82752_1634_1_1960 P C f A j i)))))))) (@ec82752_1634_1_1984 P C f A g k t j i (ec82752_1634_1_1999 P C f A g k t j i) (ec82752_1634_1_1998 P C f A g k t j i) (@ec82752_1634_1_1984 P C f A g k t j i (ec82752_1634_1_1977 P i (ec82752_1634_1_1905 P C f A g k t j)) (ec82752_1634_1_1999 P C f A g k t j i) (@ec82752_1634_1_1922 P i (ec82752_1634_1_1903 P C f A g k t j) (ec82752_1634_1_1905 P C f A g k t j) (ec82752_1634_1_1977 P i) (@ec82752_1634_1_187 P (ec82752_1634_1_588 P (ec82752_1634_1_1874 P g)) (ec82752_1634_1_591 P g) (ec82752_1634_1_1875 P k (ec82752_1634_1_1894 P C f A t j)) (ec82752_1634_1_1901 P C f A k t j) (@ec82752_1634_1_246 P (ec82752_1634_1_1874 P g) g (ec82752_1634_1_588 P) (@Eq.trans.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (ec82752_1634_1_15 P (@Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (ec82752_1634_1_171 P) g (ec82752_1634_1_1876 P g)) (ec82752_1634_1_15 P True instDecidableTrue g (ec82752_1634_1_1876 P g)) g (@ite_congr.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) True g (ec82752_1634_1_1876 P g) g (ec82752_1634_1_1876 P g) (ec82752_1634_1_171 P) instDecidableTrue (ec82752_1634_1_102 P) (fun (a : True) ↦ @Eq.refl.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) g) fun (a : Not True) ↦ @Eq.refl.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec82752_1634_1_1876 P g)) (@ec82752_1634_1_167 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) g (ec82752_1634_1_1876 P g)))) (@ec82752_1634_1_129 P (ec82752_1634_1_1894 P C f A t j) (ec82752_1634_1_1897 P C f A t j) (ec82752_1634_1_1875 P k) (@ec82752_1634_1_33 (ec82752_1634_1_324 P t) (ec82752_1634_1_172 t) (@ec82752_1634_1_75 (ec82752_1634_1_92 P t) t ec82752_1634_1_144 (@Eq.trans.{1} Int (@ite.{1} Int (@Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (ec82752_1634_1_171 P) t (ec82752_1634_1_1877 P t)) (@ite.{1} Int True instDecidableTrue t (ec82752_1634_1_1877 P t)) t (@ite_congr.{1} Int (@Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) True t (ec82752_1634_1_1877 P t) t (ec82752_1634_1_1877 P t) (ec82752_1634_1_171 P) instDecidableTrue (ec82752_1634_1_102 P) (fun (a : True) ↦ @Eq.refl.{1} Int t) fun (a : Not True) ↦ @Eq.refl.{1} Int (ec82752_1634_1_1877 P t)) (@ec82752_1634_1_167 Int t (ec82752_1634_1_1877 P t)))) (ec82752_1634_1_1885 P C f A j))))) (ec82752_1634_1_2002 P i g (ec82752_1634_1_1901 P C f A k t j))) (@ec82752_1634_1_1917 P i (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1980 P C f A k t j i) (ec82752_1634_1_1975 P C f A k t j i) (ec82752_1634_1_1990 P g i) (@ec82752_1634_1_1919 P i (ec82752_1634_1_1980 P C f A k t j i) (ec82752_1634_1_1915 P k i (ec82752_1634_1_1961 P C f A t j i)) (ec82752_1634_1_1975 P C f A k t j i) (ec82752_1634_1_1896 P k i (ec82752_1634_1_1897 P C f A t j)) (@ec82752_1634_1_1929 P i (ec82752_1634_1_1961 P C f A t j i) (ec82752_1634_1_1973 P C f A t j i) (ec82752_1634_1_1915 P k i) (ec82752_1634_1_1934 P i t (ec82752_1634_1_1885 P C f A j))))))

theorem ec82752_1634_1_2009 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @Eq.{1} Prop (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1998 P C f A g k t j i) (ec82752_1634_1_1998 P C f A g k t j i)) True → @Eq.{1} Prop (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1982 P C f A g k t j i) (ec82752_1634_1_1981 P C f A g k t j i)) True :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (hi : @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @Eq.trans.{1} Prop (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1982 P C f A g k t j i) (ec82752_1634_1_1981 P C f A g k t j i)) (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1998 P C f A g k t j i) (ec82752_1634_1_1998 P C f A g k t j i)) True (ec82752_1634_1_2008 P C f A g k t j i hi)

theorem ec82752_1634_1_2010 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @Eq.{1} Prop (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1982 P C f A g k t j i) (ec82752_1634_1_1981 P C f A g k t j i)) True :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (hi : @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ ec82752_1634_1_2009 P C f A g k t j i hi (@eq_self.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1998 P C f A g k t j i))

theorem ec82752_1634_1_2011 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1982 P C f A g k t j i) (ec82752_1634_1_1981 P C f A g k t j i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (hi : @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @of_eq_true (@Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1982 P C f A g k t j i) (ec82752_1634_1_1981 P C f A g k t j i)) (ec82752_1634_1_2010 P C f A g k t j i hi)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportSchedule
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec91734_2081_1_295 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (ec91734_2081_1_75 u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_102 ec91734_2081_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_264 P u ec91734_2081_1_88 (ec91734_2081_1_75 u) (ec91734_2081_1_250 P u) (ec91734_2081_1_289 P u)

omit h in
theorem ec91734_2081_1_297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec91734_2081_1_75 u)) (Nat.mul (nat_lit 4) ec91734_2081_1_158) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_267 P u (ec91734_2081_1_75 u) ec91734_2081_1_158 (nat_lit 4) (ec91734_2081_1_295 P u)

omit h in
theorem ec91734_2081_1_310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2081_1_93 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_102 ec91734_2081_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_262 P u ec91734_2081_1_69 (ec91734_2081_1_93 P) (ec91734_2081_1_240 P u) (ec91734_2081_1_306 P u)

omit h in
theorem ec91734_2081_1_313 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2081_1_93 P))) (Nat.mul (nat_lit 65536) ec91734_2081_1_148) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_269 P u (ec91734_2081_1_93 P) ec91734_2081_1_148 (nat_lit 65536) (ec91734_2081_1_310 P u)

omit h in
theorem ec91734_2081_1_319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2081_1_91 P) ec91734_2081_1_32) ec91734_2081_1_178 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2081_1_93 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2081_1_91 P) ec91734_2081_1_32) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_151 ec91734_2081_1_178) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_273 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2081_1_93 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2081_1_91 P) ec91734_2081_1_32) ec91734_2081_1_151 ec91734_2081_1_178 (ec91734_2081_1_313 P u)

omit h in
theorem ec91734_2081_1_328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2081_1_16 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_102 ec91734_2081_1_58) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_262 P u ec91734_2081_1_58 (ec91734_2081_1_16 P) (ec91734_2081_1_229 P u) (ec91734_2081_1_322 P u)

omit h in
theorem ec91734_2081_1_329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec91734_2081_1_16 P))) (Nat.mul (nat_lit 300) ec91734_2081_1_140) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_269 P u (ec91734_2081_1_16 P) ec91734_2081_1_140 (nat_lit 300) (ec91734_2081_1_328 P u)

omit h in
theorem ec91734_2081_1_330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (ec91734_2081_1_56 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_102 ec91734_2081_1_53) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_264 P u ec91734_2081_1_53 (ec91734_2081_1_56 P) (ec91734_2081_1_225 P u) (ec91734_2081_1_326 P u)

omit h in
theorem ec91734_2081_1_333 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (ec91734_2081_1_56 P) ec91734_2081_1_137 → @Eq.{1} Real (ec91734_2081_1_56 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec91734_2081_1_16 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_144 ec91734_2081_1_137) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_266 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec91734_2081_1_16 P)) (ec91734_2081_1_56 P) ec91734_2081_1_144 ec91734_2081_1_137 (ec91734_2081_1_329 P u)

omit h in
theorem ec91734_2081_1_338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2081_1_84 P) (ec91734_2081_1_76 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_166 ec91734_2081_1_150) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_266 P u (ec91734_2081_1_76 P) (ec91734_2081_1_84 P) ec91734_2081_1_166 ec91734_2081_1_150 (ec91734_2081_1_262 P u ec91734_2081_1_94 (ec91734_2081_1_76 P) (ec91734_2081_1_255 P u) (ec91734_2081_1_282 P u)) (ec91734_2081_1_307 P u)

omit h in
theorem ec91734_2081_1_339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_166 ec91734_2081_1_150) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_338 P u (ec91734_2081_1_82 P).2

omit h in
theorem ec91734_2081_1_344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) u (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_102 ec91734_2081_1_44) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_264 P u ec91734_2081_1_44 u (ec91734_2081_1_216 P) (ec91734_2081_1_336 P u)

omit h in
theorem ec91734_2081_1_346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_102 ec91734_2081_1_44) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_262 P u ec91734_2081_1_44 u (ec91734_2081_1_216 P) (ec91734_2081_1_336 P u)

omit h in
theorem ec91734_2081_1_347 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.mul (Nat.succ (nat_lit 65535)) ec91734_2081_1_209) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_268 P u ec91734_2081_1_209 Bool.false (nat_lit 65535) (ec91734_2081_1_339 P u)

omit h in
theorem ec91734_2081_1_352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (ec91734_2081_1_91 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_102 ec91734_2081_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_264 P u ec91734_2081_1_43 (ec91734_2081_1_91 P) (ec91734_2081_1_180 P) (ec91734_2081_1_345 P u)

omit h in
theorem ec91734_2081_1_354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2081_1_91 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_102 ec91734_2081_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_262 P u ec91734_2081_1_43 (ec91734_2081_1_91 P) (ec91734_2081_1_180 P) (ec91734_2081_1_345 P u)

omit h in
theorem ec91734_2081_1_355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec91734_2081_1_75 u)) ec91734_2081_1_161 → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec91734_2081_1_75 u)) u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_131 ec91734_2081_1_161) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_266 P u u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec91734_2081_1_75 u)) ec91734_2081_1_131 ec91734_2081_1_161 (ec91734_2081_1_346 P u)

omit h in
theorem ec91734_2081_1_356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) ec91734_2081_1_200 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_213 ec91734_2081_1_200) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_271 P u ec91734_2081_1_213 ec91734_2081_1_200 Bool.false Bool.false (ec91734_2081_1_347 P u)

omit h in
theorem ec91734_2081_1_362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) ec91734_2081_1_32 ec91734_2081_1_108 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2081_1_91 P) ec91734_2081_1_32) (Nat.add ec91734_2081_1_129 ec91734_2081_1_108) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_275 P u (ec91734_2081_1_91 P) ec91734_2081_1_32 ec91734_2081_1_129 ec91734_2081_1_108 (ec91734_2081_1_352 P u)

omit h in
theorem ec91734_2081_1_363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) u ec91734_2081_1_132 → @LE.le.{0} Real Real.instLE (ec91734_2081_1_91 P) u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_130 ec91734_2081_1_132) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_272 P u (ec91734_2081_1_91 P) u ec91734_2081_1_130 ec91734_2081_1_132 (ec91734_2081_1_354 P u)

omit h in
theorem ec91734_2081_1_377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2081_1_51 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_102 ec91734_2081_1_28) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_262 P u ec91734_2081_1_28 (ec91734_2081_1_51 P) ec91734_2081_1_101 (ec91734_2081_1_371 P u)

omit h in
theorem ec91734_2081_1_385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec91734_2081_1_119 → @LE.le.{0} Real Real.instLE (ec91734_2081_1_51 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_117 ec91734_2081_1_119) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_272 P u (ec91734_2081_1_51 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec91734_2081_1_117 ec91734_2081_1_119 (ec91734_2081_1_377 P u)

omit h in
theorem ec91734_2081_1_390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) ec91734_2081_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_102 ec91734_2081_1_8) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_264 P u ec91734_2081_1_8 ec91734_2081_1_52 ec91734_2081_1_39 (ec91734_2081_1_381 P u)

omit h in
theorem ec91734_2081_1_396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2081_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_102 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_262 P u (nat_lit 1) ec91734_2081_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2510510872637030424)) (ec91734_2081_1_391 P u)

omit h in
theorem ec91734_2081_1_397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2081_1_52) (Nat.mul (nat_lit 100) ec91734_2081_1_107) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_267 P u ec91734_2081_1_52 ec91734_2081_1_107 (nat_lit 100) (ec91734_2081_1_390 P u)

omit h in
theorem ec91734_2081_1_400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_2081_1_25)) (Nat.mul (nat_lit 69) ec91734_2081_1_106) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_269 P u ec91734_2081_1_25 ec91734_2081_1_106 (nat_lit 69) (ec91734_2081_1_396 P u)

omit h in
theorem ec91734_2081_1_403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2081_1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add (nat_lit 0) ec91734_2081_1_105) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_273 P u OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2081_1_25 (nat_lit 0) ec91734_2081_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2081_1_263 P u)) (ec91734_2081_1_395 P u)

omit h in
theorem ec91734_2081_1_404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add (nat_lit 0) ec91734_2081_1_105) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_403 P u OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit h in
theorem ec91734_2081_1_405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2081_1_52) ec91734_2081_1_113 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_2081_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2081_1_52) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_110 ec91734_2081_1_113) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_273 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_2081_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2081_1_52) ec91734_2081_1_110 ec91734_2081_1_113 (ec91734_2081_1_400 P u)

omit h in
theorem ec91734_2081_1_408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.mul (Nat.succ (nat_lit 169602035168186367)) ec91734_2081_1_111) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_268 P u ec91734_2081_1_111 Bool.true (nat_lit 169602035168186367) (ec91734_2081_1_404 P u)

omit h in
theorem ec91734_2081_1_412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) ec91734_2081_1_174 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_116 ec91734_2081_1_174) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_271 P u ec91734_2081_1_116 ec91734_2081_1_174 Bool.true Bool.true (ec91734_2081_1_408 P u)

omit h in
theorem ec91734_2081_1_414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec91734_2081_1_75 u)) u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_131 ec91734_2081_1_161) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_355 P u (ec91734_2081_1_297 P u)

omit h in
theorem ec91734_2081_1_415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_131 ec91734_2081_1_161) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_414 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91734_2081_1_75 u) u Bool.false (nat_lit 1) (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right u ec91734_2081_1_57 Bool.false (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec91734_2081_1_46 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))))

omit h in
theorem ec91734_2081_1_428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2081_1_56 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec91734_2081_1_16 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_144 ec91734_2081_1_137) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_333 P u (ec91734_2081_1_330 P u)

omit h in
theorem ec91734_2081_1_429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_144 ec91734_2081_1_137) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_428 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec91734_2081_1_7 P) ec91734_2081_1_21 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit h in
theorem ec91734_2081_1_430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.mul (Nat.succ (nat_lit 41287519830015)) ec91734_2081_1_191) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_268 P u ec91734_2081_1_191 Bool.false (nat_lit 41287519830015) (ec91734_2081_1_429 P u)

omit h in
theorem ec91734_2081_1_439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_2081_1_91 P) u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_130 ec91734_2081_1_132) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_363 P u (ec91734_2081_1_344 P u)

omit h in
theorem ec91734_2081_1_440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_130 ec91734_2081_1_132) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2081_1_439 P u (@And.left (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec91734_2081_1_49) u) (@LE.le.{0} Real Real.instLE u (ec91734_2081_1_37 (ec91734_2081_1_29 (@OfNat.ofNat.{0} Real (nat_lit 20) (@instOfNatAtLeastTwo.{0} Real (nat_lit 20) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 19) (instOfNatNat (nat_lit 19))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 18) (instOfNatNat (nat_lit 18))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P))) h)

omit h in
theorem ec91734_2081_1_444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) ec91734_2081_1_192 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_184 ec91734_2081_1_192) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2081_1_271 P u ec91734_2081_1_184 ec91734_2081_1_192 Bool.false Bool.false (ec91734_2081_1_440 P u h)

omit h in
theorem ec91734_2081_1_451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_2081_1_51 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_117 ec91734_2081_1_119) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_385 P u (ec91734_2081_1_372 P u)

omit h in
theorem ec91734_2081_1_452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_117 ec91734_2081_1_119) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_451 P u (ec91734_2081_1_6 P).1

omit h in
theorem ec91734_2081_1_453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2081_1_91 P) ec91734_2081_1_32) (Nat.add ec91734_2081_1_129 ec91734_2081_1_108) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_362 P u (ec91734_2081_1_401 P u)

omit h in
theorem ec91734_2081_1_456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.mul (Nat.succ (nat_lit 629997555)) ec91734_2081_1_176) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_268 P u ec91734_2081_1_176 Bool.false (nat_lit 629997555) (ec91734_2081_1_452 P u)

omit h in
theorem ec91734_2081_1_459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) ec91734_2081_1_230 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_179 ec91734_2081_1_230) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_271 P u ec91734_2081_1_179 ec91734_2081_1_230 Bool.false Bool.false (ec91734_2081_1_456 P u)

omit h in
theorem ec91734_2081_1_461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_213 ec91734_2081_1_200) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_356 P u (ec91734_2081_1_415 P u)

omit h in
theorem ec91734_2081_1_463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_2081_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2081_1_52) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_110 ec91734_2081_1_113) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_405 P u (ec91734_2081_1_397 P u)

omit h in
theorem ec91734_2081_1_464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_110 ec91734_2081_1_113) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_463 P u OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit h in
theorem ec91734_2081_1_465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.mul (Nat.succ (nat_lit 2467574427340799)) ec91734_2081_1_172) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_268 P u ec91734_2081_1_172 Bool.true (nat_lit 2467574427340799) (ec91734_2081_1_464 P u)

omit h in
theorem ec91734_2081_1_468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2081_1_93 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2081_1_91 P) ec91734_2081_1_32) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_151 ec91734_2081_1_178) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_319 P u (ec91734_2081_1_453 P u)

omit h in
theorem ec91734_2081_1_469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_151 ec91734_2081_1_178) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_468 P u ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91734_2081_1_91 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2081_1_91 P) (ec91734_2081_1_185 P)))

omit h in
theorem ec91734_2081_1_470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) ec91734_2081_1_205 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_223 ec91734_2081_1_205) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_271 P u ec91734_2081_1_223 ec91734_2081_1_205 Bool.true Bool.true (ec91734_2081_1_469 P u)

omit h in
theorem ec91734_2081_1_480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_184 ec91734_2081_1_192) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2081_1_444 P u h (ec91734_2081_1_430 P u)

omit h in
theorem ec91734_2081_1_481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_116 ec91734_2081_1_174) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_412 P u (ec91734_2081_1_465 P u)

omit h in
theorem ec91734_2081_1_484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_190 ec91734_2081_1_233) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_441 P u (ec91734_2081_1_461 P u)

omit h in
theorem ec91734_2081_1_488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_179 ec91734_2081_1_230) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2081_1_459 P u (ec91734_2081_1_480 P u h)

omit h in
theorem ec91734_2081_1_489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_223 ec91734_2081_1_205) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_470 P u (ec91734_2081_1_481 P u)

omit h in
theorem ec91734_2081_1_490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) ec91734_2081_1_239 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_238 ec91734_2081_1_239) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_271 P u ec91734_2081_1_238 ec91734_2081_1_239 Bool.true Bool.false (ec91734_2081_1_489 P u)

omit h in
theorem ec91734_2081_1_492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_247 ec91734_2081_1_244) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_479 P u (ec91734_2081_1_484 P u)

omit h in
theorem ec91734_2081_1_495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_238 ec91734_2081_1_239) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2081_1_490 P u (ec91734_2081_1_488 P u h)

omit h in
theorem ec91734_2081_1_496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) ec91734_2081_1_258 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_252 ec91734_2081_1_258) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2081_1_271 P u ec91734_2081_1_252 ec91734_2081_1_258 Bool.true Bool.false (ec91734_2081_1_495 P u h)

omit h in
theorem ec91734_2081_1_497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_252 ec91734_2081_1_258) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2081_1_496 P u h (ec91734_2081_1_492 P u)

omit h in
theorem ec91734_2081_1_498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) ec91734_2081_1_280 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_279 ec91734_2081_1_280) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2081_1_271 P u ec91734_2081_1_279 ec91734_2081_1_280 Bool.true Bool.true (ec91734_2081_1_497 P u h)

omit h in
theorem ec91734_2081_1_499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_271 P u

omit h in
theorem ec91734_2081_1_500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → Not (@LE.le.{0} Real Real.instLE (ec91734_2081_1_70 P) (ec91734_2081_1_74 u)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec91734_2081_1_70 P) (ec91734_2081_1_74 u))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) (Nat.add ec91734_2081_1_279 ec91734_2081_1_280) (ec91734_2081_1_498 P u h (ec91734_2081_1_494 P u (ec91734_2081_1_483 P u (ec91734_2081_1_499 P u ec91734_2081_1_237 ec91734_2081_1_241 Bool.true Bool.false (ec91734_2081_1_499 P u ec91734_2081_1_212 ec91734_2081_1_220 Bool.true Bool.true (ec91734_2081_1_268 P u ec91734_2081_1_210 Bool.true (nat_lit 3) (ec91734_2081_1_340 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec91734_2081_1_74 u) (ec91734_2081_1_70 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec91734_2081_1_70 P) (ec91734_2081_1_74 u) h_1) (ec91734_2081_1_73 u).1))) (ec91734_2081_1_477 P u)) (ec91734_2081_1_467 P u))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma offsets : exp (3 * P.X) ≤ exp (u / 4) := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec91734_2081_1_70 P) (ec91734_2081_1_74 u)) (ec91734_2081_1_500 P u h))

omit h in
@[reducible] noncomputable def ec91734_2524_1_207 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_162

omit h in
theorem ec91734_2864_1_72 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (n : Nat), @Even.{0} Nat instAddNat n → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2864_1_1 P u) n)) (@LT.lt.{0} Real Real.instLT (ec91734_2864_1_1 P u) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2864_1_1 P u) n)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec91734_2864_1_1 P u)

omit h in
theorem ec91734_2864_1_98 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec91734_2864_1_56) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec91734_2864_1_56 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec91734_2864_1_56 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_56 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4) ec91734_2864_1_56

omit h in
@[reducible] noncomputable def ec91734_2864_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_56 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_2864_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_56 (nat_lit 1)

omit h in
theorem ec91734_2864_1_119 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec91734_2864_1_56) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec91734_2864_1_56 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec91734_2864_1_56 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4) ec91734_2864_1_56 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec91734_2864_1_56 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4) ec91734_2864_1_56

omit h in
theorem ec91734_2864_1_122 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec91734_2864_1_56), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec91734_2864_1_56 s ec91734_2864_1_56 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4) ec91734_2864_1_56

omit h in
theorem ec91734_2864_1_126 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec91734_2864_1_56) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec91734_2864_1_56 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec91734_2864_1_56 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_56 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4) ec91734_2864_1_56

omit h in
@[reducible] noncomputable def ec91734_2864_1_175 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_2864_1_111

omit h in
@[reducible] noncomputable def ec91734_2864_1_222 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_186

omit h in
@[reducible] noncomputable def ec91734_2864_1_233 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_186

omit h in
theorem ec91734_2864_1_259 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec91734_2864_1_186), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 s ec91734_2864_1_186 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec91734_2864_1_186

omit h in
theorem ec91734_2864_1_273 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec91734_2864_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec91734_2864_1_186

omit h in
theorem ec91734_2864_1_274 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec91734_2864_1_186) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec91734_2864_1_186 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec91734_2864_1_186

omit h in
theorem ec91734_2864_1_280 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec91734_2864_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec91734_2864_1_186

omit h in
@[reducible] noncomputable def ec91734_2864_1_315 :
    Nat :=
  ec91734_2864_1_222 (nat_lit 1)

omit h in
theorem ec91734_2864_1_331 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec91734_2864_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec91734_2864_1_186

omit h in
theorem ec91734_2864_1_333 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec91734_2864_1_186) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec91734_2864_1_186 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec91734_2864_1_186

omit h in
@[reducible] noncomputable def ec91734_2864_1_334 :
    Nat :=
  ec91734_2864_1_233 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_2864_1_401 :
    Nat :=
  ec91734_2864_1_222 ec91734_2864_1_21

omit h in
@[reducible] noncomputable def ec91734_2864_1_407 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_2864_1_315

omit h in
@[reducible] noncomputable def ec91734_2864_1_433 :
    Nat :=
  ec91734_2864_1_233 ec91734_2864_1_21

omit h in
@[reducible] noncomputable def ec91734_2864_1_460 :
    Nat → Nat :=
  Nat.add ec91734_2864_1_401

omit h in
@[reducible] noncomputable def ec91734_2864_1_461 :
    Nat → Nat :=
  Nat.add ec91734_2864_1_407

omit h in
@[reducible] noncomputable def ec91734_2864_1_464 :
    Nat → Nat :=
  Nat.add ec91734_2864_1_433

omit h in
@[reducible] noncomputable def ec91734_2864_1_500 :
    Nat :=
  ec91734_2864_1_222 ec91734_2864_1_85

omit h in
@[reducible] noncomputable def ec91734_2864_1_514 :
    Nat :=
  ec91734_2864_1_233 ec91734_2864_1_85

omit h in
@[reducible] noncomputable def ec91734_2864_1_519 :
    Nat :=
  ec91734_2864_1_464 (nat_lit 0)

omit h in
@[reducible] noncomputable def ec91734_2864_1_533 :
    Nat :=
  ec91734_2864_1_460 (nat_lit 0)

omit h in
@[reducible] noncomputable def ec91734_2864_1_551 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_2864_1_401

omit h in
@[reducible] noncomputable def ec91734_2864_1_560 :
    Nat → Nat :=
  Nat.add ec91734_2864_1_551

omit h in
@[reducible] noncomputable def ec91734_2864_1_562 :
    Nat → Nat :=
  Nat.add ec91734_2864_1_514

omit h in
@[reducible] noncomputable def ec91734_2864_1_580 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_2864_1_500

omit h in
@[reducible] noncomputable def ec91734_2864_1_601 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_596

omit h in
@[reducible] noncomputable def ec91734_2864_1_602 :
    Nat → Nat :=
  Nat.add ec91734_2864_1_580

omit h in
@[reducible] noncomputable def ec91734_2864_1_606 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_596

omit h in
@[reducible] noncomputable def ec91734_2864_1_610 :
    Nat :=
  ec91734_2864_1_601 (nat_lit 1)

omit h in
theorem ec91734_2864_1_614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec91734_2864_1_56 (ec91734_2864_1_470 P u) ec91734_2864_1_56 (ec91734_2864_1_470 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_122 (ec91734_2864_1_470 P u)

omit h in
@[reducible] noncomputable def ec91734_2864_1_615 :
    Nat :=
  ec91734_2864_1_606 (nat_lit 1)

omit h in
theorem ec91734_2864_1_637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_632 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2864_1_632 P u)

omit h in
@[reducible] noncomputable def ec91734_2864_1_641 :
    Nat :=
  ec91734_2864_1_601 ec91734_2864_1_25

omit h in
@[reducible] noncomputable def ec91734_2864_1_643 :
    Nat :=
  ec91734_2864_1_606 ec91734_2864_1_25

omit h in
@[reducible] noncomputable def ec91734_2864_1_674 :
    Nat :=
  ec91734_2864_1_601 ec91734_2864_1_90

omit h in
@[reducible] noncomputable def ec91734_2864_1_675 :
    Nat :=
  ec91734_2864_1_606 ec91734_2864_1_90

omit h in
@[reducible] noncomputable def ec91734_2864_1_679 :
    Nat :=
  ec91734_2864_1_460 ec91734_2864_1_315

omit h in
@[reducible] noncomputable def ec91734_2864_1_680 :
    Nat :=
  ec91734_2864_1_464 ec91734_2864_1_334

omit h in
@[reducible] noncomputable def ec91734_2864_1_681 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_2864_1_641

omit h in
@[reducible] noncomputable def ec91734_2864_1_689 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_672

omit h in
@[reducible] noncomputable def ec91734_2864_1_690 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_672

omit h in
@[reducible] noncomputable def ec91734_2864_1_696 :
    Nat :=
  ec91734_2864_1_601 ec91734_2864_1_203

omit h in
@[reducible] noncomputable def ec91734_2864_1_700 :
    Nat :=
  ec91734_2864_1_689 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_2864_1_714 :
    Nat :=
  ec91734_2864_1_562 ec91734_2864_1_334

omit h in
@[reducible] noncomputable def ec91734_2864_1_715 :
    Nat :=
  ec91734_2864_1_606 ec91734_2864_1_203

omit h in
theorem ec91734_2864_1_717 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91734_2864_1_683 P))) (ec91734_2864_1_683 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91734_2864_1_683 P)).2

omit h in
@[reducible] noncomputable def ec91734_2864_1_723 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 10)) ec91734_2864_1_681

omit h in
@[reducible] noncomputable def ec91734_2864_1_733 :
    Nat :=
  ec91734_2864_1_464 ec91734_2864_1_514

omit h in
@[reducible] noncomputable def ec91734_2864_1_735 :
    Nat :=
  ec91734_2864_1_689 ec91734_2864_1_10

omit h in
@[reducible] noncomputable def ec91734_2864_1_737 :
    Nat :=
  ec91734_2864_1_601 ec91734_2864_1_327

omit h in
@[reducible] noncomputable def ec91734_2864_1_742 :
    Nat :=
  ec91734_2864_1_690 ec91734_2864_1_10

omit h in
@[reducible] noncomputable def ec91734_2864_1_746 :
    Nat :=
  ec91734_2864_1_562 ec91734_2864_1_433

omit h in
@[reducible] noncomputable def ec91734_2864_1_747 :
    Nat :=
  ec91734_2864_1_606 ec91734_2864_1_327

omit h in
@[reducible] noncomputable def ec91734_2864_1_763 :
    Nat :=
  Nat.mul (nat_lit 8) ec91734_2864_1_715

omit h in
@[reducible] noncomputable def ec91734_2864_1_770 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_758

omit h in
@[reducible] noncomputable def ec91734_2864_1_771 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_758

omit h in
@[reducible] noncomputable def ec91734_2864_1_783 :
    Nat :=
  Nat.mul (nat_lit 70) ec91734_2864_1_735

omit h in
@[reducible] noncomputable def ec91734_2864_1_784 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec91734_2864_1_742

omit h in
@[reducible] noncomputable def ec91734_2864_1_790 :
    Nat :=
  ec91734_2864_1_771 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_2864_1_791 :
    Nat :=
  ec91734_2864_1_606 ec91734_2864_1_406

omit h in
@[reducible] noncomputable def ec91734_2864_1_795 :
    Nat :=
  ec91734_2864_1_770 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_2864_1_796 :
    Nat :=
  ec91734_2864_1_690 ec91734_2864_1_94

omit h in
@[reducible] noncomputable def ec91734_2864_1_799 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_2864_1_735

omit h in
@[reducible] noncomputable def ec91734_2864_1_805 :
    Nat :=
  ec91734_2864_1_689 ec91734_2864_1_94

omit h in
@[reducible] noncomputable def ec91734_2864_1_822 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec91734_2864_1_795

omit h in
@[reducible] noncomputable def ec91734_2864_1_824 :
    Nat :=
  ec91734_2864_1_601 ec91734_2864_1_524

omit h in
@[reducible] noncomputable def ec91734_2864_1_827 :
    Nat :=
  ec91734_2864_1_606 ec91734_2864_1_524

omit h in
@[reducible] noncomputable def ec91734_2864_1_829 :
    Nat :=
  ec91734_2864_1_690 ec91734_2864_1_199

omit h in
@[reducible] noncomputable def ec91734_2864_1_830 :
    Nat :=
  Nat.mul (nat_lit 2) ec91734_2864_1_796

omit h in
@[reducible] noncomputable def ec91734_2864_1_833 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_2864_1_790

omit h in
@[reducible] noncomputable def ec91734_2864_1_835 :
    Nat :=
  ec91734_2864_1_771 ec91734_2864_1_16

omit h in
@[reducible] noncomputable def ec91734_2864_1_839 :
    Nat :=
  Nat.mul (nat_lit 70) ec91734_2864_1_790

omit h in
@[reducible] noncomputable def ec91734_2864_1_842 :
    Nat :=
  ec91734_2864_1_689 ec91734_2864_1_199

omit h in
@[reducible] noncomputable def ec91734_2864_1_845 :
    Nat :=
  ec91734_2864_1_770 ec91734_2864_1_16

omit h in
@[reducible] noncomputable def ec91734_2864_1_853 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7378697629483820646329)) ec91734_2864_1_799

omit h in
@[reducible] noncomputable def ec91734_2864_1_860 :
    Nat :=
  ec91734_2864_1_689 ec91734_2864_1_335

omit h in
@[reducible] noncomputable def ec91734_2864_1_862 :
    Nat :=
  Nat.mul (nat_lit 4) ec91734_2864_1_845

omit h in
@[reducible] noncomputable def ec91734_2864_1_864 :
    Nat :=
  Nat.mul (nat_lit 100) ec91734_2864_1_829

omit h in
@[reducible] noncomputable def ec91734_2864_1_869 :
    Nat :=
  ec91734_2864_1_771 ec91734_2864_1_83

omit h in
@[reducible] noncomputable def ec91734_2864_1_872 :
    Nat :=
  Nat.mul (nat_lit 2) ec91734_2864_1_842

omit h in
@[reducible] noncomputable def ec91734_2864_1_878 :
    Nat :=
  ec91734_2864_1_690 ec91734_2864_1_335

omit h in
@[reducible] noncomputable def ec91734_2864_1_879 :
    Nat :=
  ec91734_2864_1_770 ec91734_2864_1_83

omit h in
@[reducible] noncomputable def ec91734_2864_1_886 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 11068046444225730969389)) ec91734_2864_1_833

omit h in
@[reducible] noncomputable def ec91734_2864_1_896 :
    Nat :=
  ec91734_2864_1_689 ec91734_2864_1_378

omit h in
@[reducible] noncomputable def ec91734_2864_1_898 :
    Nat :=
  ec91734_2864_1_690 ec91734_2864_1_378

omit h in
@[reducible] noncomputable def ec91734_2864_1_902 :
    Nat :=
  ec91734_2864_1_770 ec91734_2864_1_179

omit h in
@[reducible] noncomputable def ec91734_2864_1_904 :
    Nat :=
  ec91734_2864_1_771 ec91734_2864_1_179

omit h in
@[reducible] noncomputable def ec91734_2864_1_922 :
    Nat :=
  ec91734_2864_1_689 ec91734_2864_1_528

omit h in
@[reducible] noncomputable def ec91734_2864_1_925 :
    Nat :=
  Nat.add ec91734_2864_1_714 ec91734_2864_1_401

omit h in
@[reducible] noncomputable def ec91734_2864_1_926 :
    Nat :=
  ec91734_2864_1_562 ec91734_2864_1_679

omit h in
@[reducible] noncomputable def ec91734_2864_1_928 :
    Nat :=
  Nat.mul (nat_lit 3) ec91734_2864_1_904

omit h in
@[reducible] noncomputable def ec91734_2864_1_930 :
    Nat :=
  Nat.add ec91734_2864_1_680 ec91734_2864_1_500

omit h in
@[reducible] noncomputable def ec91734_2864_1_931 :
    Nat :=
  ec91734_2864_1_771 ec91734_2864_1_304

omit h in
@[reducible] noncomputable def ec91734_2864_1_932 :
    Nat :=
  Nat.add ec91734_2864_1_733 ec91734_2864_1_315

omit h in
@[reducible] noncomputable def ec91734_2864_1_934 :
    Nat :=
  ec91734_2864_1_690 ec91734_2864_1_528

omit h in
@[reducible] noncomputable def ec91734_2864_1_936 :
    Nat :=
  ec91734_2864_1_770 ec91734_2864_1_304

omit h in
@[reducible] noncomputable def ec91734_2864_1_939 :
    Nat :=
  Nat.mul (nat_lit 100) ec91734_2864_1_902

omit h in
@[reducible] noncomputable def ec91734_2864_1_941 :
    Nat :=
  Nat.add ec91734_2864_1_746 ec91734_2864_1_315

omit h in
@[reducible] noncomputable def ec91734_2864_1_955 :
    Nat :=
  ec91734_2864_1_689 ec91734_2864_1_592

omit h in
@[reducible] noncomputable def ec91734_2864_1_960 :
    Nat :=
  Nat.mul (nat_lit 20) ec91734_2864_1_922

omit h in
@[reducible] noncomputable def ec91734_2864_1_962 :
    Nat :=
  ec91734_2864_1_771 ec91734_2864_1_363

omit h in
@[reducible] noncomputable def ec91734_2864_1_968 :
    Nat :=
  ec91734_2864_1_770 ec91734_2864_1_363

omit h in
@[reducible] noncomputable def ec91734_2864_1_971 :
    Nat :=
  Nat.add ec91734_2864_1_641 ec91734_2864_1_610

omit h in
theorem ec91734_2864_1_972 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec91734_2864_1_56 (ec91734_2864_1_881 P) ec91734_2864_1_56 (ec91734_2864_1_881 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_122 (ec91734_2864_1_881 P)

omit h in
@[reducible] noncomputable def ec91734_2864_1_975 :
    Nat :=
  ec91734_2864_1_690 ec91734_2864_1_592

omit h in
theorem ec91734_2864_1_983 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_956 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2864_1_956 P)

omit h in
@[reducible] noncomputable def ec91734_2864_1_988 :
    Nat :=
  ec91734_2864_1_689 ec91734_2864_1_619

omit h in
@[reducible] noncomputable def ec91734_2864_1_991 :
    Nat :=
  ec91734_2864_1_771 ec91734_2864_1_483

omit h in
@[reducible] noncomputable def ec91734_2864_1_997 :
    Nat :=
  ec91734_2864_1_690 ec91734_2864_1_619

omit h in
@[reducible] noncomputable def ec91734_2864_1_999 :
    Nat :=
  ec91734_2864_1_770 ec91734_2864_1_483

omit h in
@[reducible] noncomputable def ec91734_2864_1_1010 :
    Nat :=
  ec91734_2864_1_690 ec91734_2864_1_651

omit h in
@[reducible] noncomputable def ec91734_2864_1_1014 :
    Nat :=
  ec91734_2864_1_771 ec91734_2864_1_599

omit h in
@[reducible] noncomputable def ec91734_2864_1_1017 :
    Nat :=
  ec91734_2864_1_689 ec91734_2864_1_651

omit h in
@[reducible] noncomputable def ec91734_2864_1_1034 :
    Nat :=
  ec91734_2864_1_770 ec91734_2864_1_629

omit h in
@[reducible] noncomputable def ec91734_2864_1_1036 :
    Nat :=
  Nat.mul (nat_lit 2) ec91734_2864_1_1010

omit h in
@[reducible] noncomputable def ec91734_2864_1_1041 :
    Nat :=
  ec91734_2864_1_771 ec91734_2864_1_629

omit h in
@[reducible] noncomputable def ec91734_2864_1_1042 :
    Nat :=
  Nat.add ec91734_2864_1_643 ec91734_2864_1_696

omit h in
@[reducible] noncomputable def ec91734_2864_1_1056 :
    Nat :=
  Nat.add ec91734_2864_1_674 ec91734_2864_1_696

omit h in
@[reducible] noncomputable def ec91734_2864_1_1062 :
    Nat :=
  Nat.mul (nat_lit 20) ec91734_2864_1_1041

omit h in
@[reducible] noncomputable def ec91734_2864_1_1066 :
    Nat :=
  ec91734_2864_1_770 ec91734_2864_1_639

omit h in
@[reducible] noncomputable def ec91734_2864_1_1067 :
    Nat :=
  ec91734_2864_1_771 ec91734_2864_1_639

omit h in
@[reducible] noncomputable def ec91734_2864_1_1072 :
    Nat :=
  ec91734_2864_1_58 ec91734_2864_1_1042

omit h in
@[reducible] noncomputable def ec91734_2864_1_1076 :
    Nat :=
  ec91734_2864_1_461 ec91734_2864_1_930

omit h in
@[reducible] noncomputable def ec91734_2864_1_1077 :
    Nat :=
  ec91734_2864_1_461 ec91734_2864_1_925

omit h in
@[reducible] noncomputable def ec91734_2864_1_1079 :
    Nat :=
  ec91734_2864_1_771 ec91734_2864_1_670

omit h in
@[reducible] noncomputable def ec91734_2864_1_1080 :
    Nat :=
  ec91734_2864_1_770 ec91734_2864_1_670

omit h in
theorem ec91734_2864_1_1086 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec91734_2864_1_789 P) (ec91734_2864_1_656 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_789 P) (ec91734_2864_1_656 P u)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec91734_2864_1_789 P) (ec91734_2864_1_656 P u)

omit h in
@[reducible] noncomputable def ec91734_2864_1_1095 :
    Nat :=
  ec91734_2864_1_560 ec91734_2864_1_941

omit h in
@[reducible] noncomputable def ec91734_2864_1_1097 :
    Nat :=
  ec91734_2864_1_771 ec91734_2864_1_698

omit h in
@[reducible] noncomputable def ec91734_2864_1_1098 :
    Nat :=
  Nat.add ec91734_2864_1_696 ec91734_2864_1_737

omit h in
@[reducible] noncomputable def ec91734_2864_1_1099 :
    Nat :=
  Nat.add ec91734_2864_1_824 ec91734_2864_1_641

omit h in
@[reducible] noncomputable def ec91734_2864_1_1100 :
    Nat :=
  ec91734_2864_1_770 ec91734_2864_1_698

omit h in
@[reducible] noncomputable def ec91734_2864_1_1113 :
    Nat :=
  Nat.mul (nat_lit 2) ec91734_2864_1_1100

omit h in
@[reducible] noncomputable def ec91734_2864_1_1115 :
    Nat :=
  ec91734_2864_1_602 ec91734_2864_1_932

omit h in
@[reducible] noncomputable def ec91734_2864_1_1129 :
    Nat :=
  Nat.add ec91734_2864_1_830 ec91734_2864_1_700

omit h in
@[reducible] noncomputable def ec91734_2864_1_1141 :
    Nat :=
  Nat.add ec91734_2864_1_763 ec91734_2864_1_824

omit h in
@[reducible] noncomputable def ec91734_2864_1_1150 :
    Nat :=
  ec91734_2864_1_55 ec91734_2864_1_1129

omit h in
@[reducible] noncomputable def ec91734_2864_1_1197 :
    Nat :=
  ec91734_2864_1_35 ec91734_2864_1_1141

omit h in
@[reducible] noncomputable def ec91734_2864_1_1221 :
    Nat :=
  Nat.add ec91734_2864_1_864 ec91734_2864_1_783

omit h in
@[reducible] noncomputable def ec91734_2864_1_1234 :
    Nat :=
  Nat.add ec91734_2864_1_898 ec91734_2864_1_805

omit h in
@[reducible] noncomputable def ec91734_2864_1_1241 :
    Nat :=
  Nat.add ec91734_2864_1_615 ec91734_2864_1_1056

omit h in
@[reducible] noncomputable def ec91734_2864_1_1245 :
    Nat :=
  Nat.add ec91734_2864_1_784 ec91734_2864_1_934

omit h in
@[reducible] noncomputable def ec91734_2864_1_1254 :
    Nat :=
  ec91734_2864_1_7 ec91734_2864_1_1234

omit h in
@[reducible] noncomputable def ec91734_2864_1_1255 :
    Nat :=
  Nat.add ec91734_2864_1_939 ec91734_2864_1_839

omit h in
@[reducible] noncomputable def ec91734_2864_1_1258 :
    Nat :=
  ec91734_2864_1_48 ec91734_2864_1_1241

omit h in
@[reducible] noncomputable def ec91734_2864_1_1262 :
    Nat :=
  ec91734_2864_1_53 ec91734_2864_1_1245

omit h in
@[reducible] noncomputable def ec91734_2864_1_1267 :
    Nat :=
  Nat.add ec91734_2864_1_936 ec91734_2864_1_869

omit h in
@[reducible] noncomputable def ec91734_2864_1_1268 :
    Nat :=
  Nat.add ec91734_2864_1_862 ec91734_2864_1_931

omit h in
@[reducible] noncomputable def ec91734_2864_1_1269 :
    Nat :=
  Nat.add ec91734_2864_1_827 ec91734_2864_1_971

omit h in
@[reducible] noncomputable def ec91734_2864_1_1274 :
    Nat :=
  ec91734_2864_1_35 ec91734_2864_1_1255

omit h in
@[reducible] noncomputable def ec91734_2864_1_1275 :
    Nat :=
  Nat.add ec91734_2864_1_878 ec91734_2864_1_960

omit h in
@[reducible] noncomputable def ec91734_2864_1_1276 :
    Nat :=
  Nat.add ec91734_2864_1_999 ec91734_2864_1_835

omit h in
@[reducible] noncomputable def ec91734_2864_1_1277 :
    Nat :=
  Nat.add ec91734_2864_1_934 ec91734_2864_1_896

omit h in
@[reducible] noncomputable def ec91734_2864_1_1283 :
    Nat :=
  ec91734_2864_1_7 ec91734_2864_1_1267

omit h in
@[reducible] noncomputable def ec91734_2864_1_1284 :
    Nat :=
  ec91734_2864_1_7 ec91734_2864_1_1268

omit h in
@[reducible] noncomputable def ec91734_2864_1_1286 :
    Nat :=
  ec91734_2864_1_48 ec91734_2864_1_1269

omit h in
@[reducible] noncomputable def ec91734_2864_1_1288 :
    Nat :=
  Nat.add ec91734_2864_1_675 ec91734_2864_1_1098

omit h in
@[reducible] noncomputable def ec91734_2864_1_1292 :
    Nat :=
  ec91734_2864_1_51 ec91734_2864_1_1275

omit h in
@[reducible] noncomputable def ec91734_2864_1_1293 :
    Nat :=
  ec91734_2864_1_53 ec91734_2864_1_1276

omit h in
@[reducible] noncomputable def ec91734_2864_1_1294 :
    Nat :=
  ec91734_2864_1_7 ec91734_2864_1_1277

omit h in
@[reducible] noncomputable def ec91734_2864_1_1298 :
    Nat :=
  Nat.add ec91734_2864_1_822 ec91734_2864_1_1034

omit h in
@[reducible] noncomputable def ec91734_2864_1_1305 :
    Nat :=
  ec91734_2864_1_48 ec91734_2864_1_1288

omit h in
@[reducible] noncomputable def ec91734_2864_1_1309 :
    Nat :=
  Nat.add ec91734_2864_1_1036 ec91734_2864_1_860

omit h in
@[reducible] noncomputable def ec91734_2864_1_1325 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 599)) ec91734_2864_1_1298

omit h in
@[reducible] noncomputable def ec91734_2864_1_1327 :
    Nat :=
  Nat.add ec91734_2864_1_975 ec91734_2864_1_988

omit h in
@[reducible] noncomputable def ec91734_2864_1_1328 :
    Nat :=
  Nat.add ec91734_2864_1_791 ec91734_2864_1_1099

omit h in
@[reducible] noncomputable def ec91734_2864_1_1335 :
    Nat :=
  ec91734_2864_1_51 ec91734_2864_1_1309

omit h in
@[reducible] noncomputable def ec91734_2864_1_1346 :
    Nat :=
  Nat.add ec91734_2864_1_879 ec91734_2864_1_1079

omit h in
@[reducible] noncomputable def ec91734_2864_1_1347 :
    Nat :=
  ec91734_2864_1_55 ec91734_2864_1_1327

omit h in
@[reducible] noncomputable def ec91734_2864_1_1355 :
    Nat :=
  Nat.add ec91734_2864_1_997 ec91734_2864_1_1017

omit h in
theorem ec91734_2864_1_1357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec91734_2864_1_1134 P u) (ec91734_2864_1_789 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_1134 P u) (ec91734_2864_1_789 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec91734_2864_1_1134 P u) (ec91734_2864_1_789 P)

omit h in
@[reducible] noncomputable def ec91734_2864_1_1359 :
    Nat :=
  ec91734_2864_1_7 ec91734_2864_1_1346

omit h in
@[reducible] noncomputable def ec91734_2864_1_1361 :
    Nat :=
  Nat.add ec91734_2864_1_968 ec91734_2864_1_1062

omit h in
@[reducible] noncomputable def ec91734_2864_1_1362 :
    Nat :=
  Nat.add ec91734_2864_1_1034 ec91734_2864_1_991

omit h in
@[reducible] noncomputable def ec91734_2864_1_1365 :
    Nat :=
  ec91734_2864_1_55 ec91734_2864_1_1355

omit h in
@[reducible] noncomputable def ec91734_2864_1_1367 :
    Nat :=
  ec91734_2864_1_55 ec91734_2864_1_1361

omit h in
@[reducible] noncomputable def ec91734_2864_1_1368 :
    Nat :=
  ec91734_2864_1_53 ec91734_2864_1_1362

omit h in
@[reducible] noncomputable def ec91734_2864_1_1373 :
    Nat :=
  Nat.add ec91734_2864_1_1113 ec91734_2864_1_962

omit h in
@[reducible] noncomputable def ec91734_2864_1_1374 :
    Nat :=
  Nat.add ec91734_2864_1_1080 ec91734_2864_1_1014

omit h in
@[reducible] noncomputable def ec91734_2864_1_1395 :
    Nat :=
  ec91734_2864_1_7 ec91734_2864_1_1374

omit h in
@[reducible] noncomputable def ec91734_2864_1_1396 :
    Nat :=
  ec91734_2864_1_55 ec91734_2864_1_1373

omit h in
@[reducible] noncomputable def ec91734_2864_1_1403 :
    Nat :=
  Nat.add ec91734_2864_1_1066 ec91734_2864_1_1097

omit h in
@[reducible] noncomputable def ec91734_2864_1_1406 :
    Nat :=
  Nat.add ec91734_2864_1_1254 ec91734_2864_1_853

omit h in
theorem ec91734_2864_1_1409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec91734_2864_1_170 P u) (ec91734_2864_1_1372 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_170 P u) (ec91734_2864_1_1372 P u)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec91734_2864_1_170 P u) (ec91734_2864_1_1372 P u)

omit h in
@[reducible] noncomputable def ec91734_2864_1_1420 :
    Nat :=
  ec91734_2864_1_7 ec91734_2864_1_1403

omit h in
@[reducible] noncomputable def ec91734_2864_1_1428 :
    Nat :=
  Nat.add ec91734_2864_1_886 ec91734_2864_1_1274

omit h in
@[reducible] noncomputable def ec91734_2864_1_1435 :
    Nat :=
  Nat.add ec91734_2864_1_723 ec91734_2864_1_1328

omit h in
theorem ec91734_2864_1_1460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec91734_2864_1_1430 P u) (ec91734_2864_1_170 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_1430 P u) (ec91734_2864_1_170 P u)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec91734_2864_1_1430 P u) (ec91734_2864_1_170 P u)

omit h in
theorem ec91734_2864_1_1476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1468 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1468 P u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_186 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_280 (ec91734_2864_1_1468 P u)

omit h in
theorem ec91734_2864_1_1477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1468 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1468 P u) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_331 (ec91734_2864_1_1468 P u)

omit h in
theorem ec91734_2864_1_1478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1468 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1468 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_186 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_273 (ec91734_2864_1_1468 P u)

omit h in
theorem ec91734_2864_1_1479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1468 P u) ec91734_2864_1_186 (ec91734_2864_1_1468 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_259 (ec91734_2864_1_1468 P u)

omit h in
theorem ec91734_2864_1_1480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1475 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1475 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1475 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2864_1_1475 P u)

omit h in
theorem ec91734_2864_1_1481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1475 P u) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91734_2864_1_1475 P u)

omit h in
theorem ec91734_2864_1_1482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1475 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2864_1_1475 P u)

omit h in
theorem ec91734_2864_1_1483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1475 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1475 P u) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1475 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2864_1_1475 P u)

omit h in
@[reducible] noncomputable def ec91734_2864_1_1486 :
    Nat :=
  Nat.add ec91734_2864_1_1150 ec91734_2864_1_1292

omit h in
@[reducible] noncomputable def ec91734_2864_1_1489 :
    Nat :=
  Nat.add ec91734_2864_1_1305 ec91734_2864_1_1197

omit h in
@[reducible] noncomputable def ec91734_2864_1_1495 :
    Nat :=
  Nat.add ec91734_2864_1_1286 ec91734_2864_1_1258

omit h in
@[reducible] noncomputable def ec91734_2864_1_1505 :
    Nat :=
  Nat.add ec91734_2864_1_1284 ec91734_2864_1_1293

omit h in
@[reducible] noncomputable def ec91734_2864_1_1511 :
    Nat :=
  Nat.add ec91734_2864_1_1347 ec91734_2864_1_1262

omit h in
@[reducible] noncomputable def ec91734_2864_1_1513 :
    Nat :=
  Nat.add ec91734_2864_1_1072 ec91734_2864_1_1435

omit h in
@[reducible] noncomputable def ec91734_2864_1_1518 :
    Nat :=
  Nat.add ec91734_2864_1_1294 ec91734_2864_1_1365

omit h in
@[reducible] noncomputable def ec91734_2864_1_1534 :
    Nat :=
  Nat.add ec91734_2864_1_1283 ec91734_2864_1_1428

omit h in
@[reducible] noncomputable def ec91734_2864_1_1537 :
    Nat :=
  Nat.add ec91734_2864_1_1395 ec91734_2864_1_1359

omit h in
@[reducible] noncomputable def ec91734_2864_1_1540 :
    Nat :=
  Nat.add ec91734_2864_1_1420 ec91734_2864_1_1367

omit h in
theorem ec91734_2864_1_1548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1543 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1543 P u) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_331 (ec91734_2864_1_1543 P u)

omit h in
theorem ec91734_2864_1_1550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1543 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1543 P u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_186 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_280 (ec91734_2864_1_1543 P u)

omit h in
theorem ec91734_2864_1_1551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1543 P u) ec91734_2864_1_186 (ec91734_2864_1_1543 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_259 (ec91734_2864_1_1543 P u)

omit h in
theorem ec91734_2864_1_1552 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1543 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1543 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_186 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_273 (ec91734_2864_1_1543 P u)

omit h in
theorem ec91734_2864_1_1553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1549 P u) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91734_2864_1_1549 P u)

omit h in
theorem ec91734_2864_1_1554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1549 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1549 P u) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1549 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2864_1_1549 P u)

omit h in
theorem ec91734_2864_1_1555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1549 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1549 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1549 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2864_1_1549 P u)

omit h in
theorem ec91734_2864_1_1556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1549 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2864_1_1549 P u)

omit h in
@[reducible] noncomputable def ec91734_2864_1_1567 :
    Nat :=
  Nat.add ec91734_2864_1_1221 ec91734_2864_1_1518

omit h in
theorem ec91734_2864_1_1575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1564 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1564 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_186 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_273 (ec91734_2864_1_1564 P u)

omit h in
theorem ec91734_2864_1_1576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1564 P u) ec91734_2864_1_186 (ec91734_2864_1_1564 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_259 (ec91734_2864_1_1564 P u)

omit h in
theorem ec91734_2864_1_1577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1564 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1564 P u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_186 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_280 (ec91734_2864_1_1564 P u)

omit h in
theorem ec91734_2864_1_1578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1564 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1564 P u) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_331 (ec91734_2864_1_1564 P u)

omit h in
theorem ec91734_2864_1_1580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1574 P u) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91734_2864_1_1574 P u)

omit h in
theorem ec91734_2864_1_1581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1574 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1574 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1574 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2864_1_1574 P u)

omit h in
theorem ec91734_2864_1_1582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1574 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2864_1_1574 P u)

omit h in
theorem ec91734_2864_1_1583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1574 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1574 P u) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1574 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2864_1_1574 P u)

omit h in
@[reducible] noncomputable def ec91734_2864_1_1585 :
    Nat :=
  Nat.add ec91734_2864_1_1335 ec91734_2864_1_1511

omit h in
@[reducible] noncomputable def ec91734_2864_1_1589 :
    Nat :=
  Nat.add ec91734_2864_1_1396 ec91734_2864_1_1505

omit h in
theorem ec91734_2864_1_1596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1593 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1593 P u) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_331 (ec91734_2864_1_1593 P u)

omit h in
theorem ec91734_2864_1_1597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1593 P u) ec91734_2864_1_186 (ec91734_2864_1_1593 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_259 (ec91734_2864_1_1593 P u)

omit h in
theorem ec91734_2864_1_1598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1593 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1593 P u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_186 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_280 (ec91734_2864_1_1593 P u)

omit h in
theorem ec91734_2864_1_1599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1593 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1593 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_186 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_273 (ec91734_2864_1_1593 P u)

omit h in
theorem ec91734_2864_1_1601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1600 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1600 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1600 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2864_1_1600 P u)

omit h in
@[reducible] noncomputable def ec91734_2864_1_1602 :
    Nat :=
  Nat.add ec91734_2864_1_1325 ec91734_2864_1_1537

omit h in
theorem ec91734_2864_1_1603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1600 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2864_1_1600 P u)

omit h in
@[reducible] noncomputable def ec91734_2864_1_1614 :
    Nat :=
  Nat.add ec91734_2864_1_1495 ec91734_2864_1_1489

omit h in
@[reducible] noncomputable def ec91734_2864_1_1615 :
    Nat :=
  Nat.add ec91734_2864_1_1368 ec91734_2864_1_1540

omit h in
theorem ec91734_2864_1_1635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_186 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_273 (ec91734_2864_1_1621 P u)

omit h in
theorem ec91734_2864_1_1636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_331 (ec91734_2864_1_1621 P u)

omit h in
theorem ec91734_2864_1_1638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_186 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_280 (ec91734_2864_1_1621 P u)

omit h in
theorem ec91734_2864_1_1639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u) ec91734_2864_1_186 (ec91734_2864_1_1621 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_259 (ec91734_2864_1_1621 P u)

omit h in
@[reducible] noncomputable def ec91734_2864_1_1644 :
    Nat :=
  Nat.add ec91734_2864_1_1406 ec91734_2864_1_1567

omit h in
theorem ec91734_2864_1_1652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec91734_2864_1_276 (ec91734_2864_1_1649 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec91734_2864_1_276 (ec91734_2864_1_1649 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_276 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 36) ec91734_2864_1_276 (ec91734_2864_1_1649 P u)

omit h in
theorem ec91734_2864_1_1655 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1653 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1653 P u) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1653 P u) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2864_1_1653 P u)

omit h in
theorem ec91734_2864_1_1656 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1653 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1653 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1653 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2864_1_1653 P u)

omit h in
theorem ec91734_2864_1_1660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790517935282589700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282589700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790517935282589700) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u)

omit h in
theorem ec91734_2864_1_1661 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790517935282589700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282589700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790517935282589700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_672 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u)

omit h in
theorem ec91734_2864_1_1662 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790517935282589700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282589700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790517935282589700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_672 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u)

omit h in
theorem ec91734_2864_1_1664 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u) ec91734_2864_1_672 (ec91734_2864_1_1645 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u)

omit h in
theorem ec91734_2864_1_1665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1663 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1663 P u) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2864_1_1663 P u)

omit h in
theorem ec91734_2864_1_1666 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1663 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1663 P u) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_2864_1_1663 P u)

omit h in
theorem ec91734_2864_1_1667 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1663 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1663 P u) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2864_1_1663 P u)

omit h in
theorem ec91734_2864_1_1668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1663 P u) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1663 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_2864_1_1663 P u)

omit h in
theorem ec91734_2864_1_1669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1663 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1663 P u) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_2864_1_1663 P u)

omit h in
theorem ec91734_2864_1_1670 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2864_1_1663 P u)

omit h in
theorem ec91734_2864_1_1671 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1663 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1663 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2864_1_1663 P u)

omit h in
theorem ec91734_2864_1_1672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2864_1_1663 P u)

omit h in
@[reducible] noncomputable def ec91734_2864_1_1675 :
    Nat :=
  Nat.add ec91734_2864_1_1486 ec91734_2864_1_1585

omit h in
theorem ec91734_2864_1_1677 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1468 P u) ec91734_2864_1_85 (ec91734_2864_1_1391 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1477 P u ec91734_2864_1_85 (ec91734_2864_1_656 P u) (ec91734_2864_1_1391 P u) (ec91734_2864_1_1479 P u)

omit h in
theorem ec91734_2864_1_1678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1468 P u)) (ec91734_2864_1_656 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_186 ec91734_2864_1_85) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1476 P u ec91734_2864_1_85 (ec91734_2864_1_656 P u) (ec91734_2864_1_1391 P u) (ec91734_2864_1_1479 P u)

omit h in
@[reducible] noncomputable def ec91734_2864_1_1692 :
    Nat :=
  Nat.add ec91734_2864_1_1534 ec91734_2864_1_1615

omit h in
@[reducible] noncomputable def ec91734_2864_1_1711 :
    Nat :=
  Nat.add ec91734_2864_1_1589 ec91734_2864_1_1602

omit h in
theorem ec91734_2864_1_1712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 228) ec91734_2864_1_596 (ec91734_2864_1_1710 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 228) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 228) ec91734_2864_1_596 (ec91734_2864_1_1710 P u) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 228) ec91734_2864_1_596 (ec91734_2864_1_1710 P u)

omit h in
theorem ec91734_2864_1_1713 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 228) ec91734_2864_1_596 (ec91734_2864_1_1710 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 228) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 228) ec91734_2864_1_596 (ec91734_2864_1_1710 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_596 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 228) ec91734_2864_1_596 (ec91734_2864_1_1710 P u)

omit h in
theorem ec91734_2864_1_1714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 228) ec91734_2864_1_596 (ec91734_2864_1_1710 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 228) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 228) ec91734_2864_1_596 (ec91734_2864_1_1710 P u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_596 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 228) ec91734_2864_1_596 (ec91734_2864_1_1710 P u)

omit h in
theorem ec91734_2864_1_1716 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 228) ec91734_2864_1_596 (ec91734_2864_1_1710 P u) ec91734_2864_1_596 (ec91734_2864_1_1710 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 228) ec91734_2864_1_596 (ec91734_2864_1_1710 P u)

omit h in
theorem ec91734_2864_1_1717 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1715 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1715 P u) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2864_1_1715 P u)

omit h in
theorem ec91734_2864_1_1718 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1715 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1715 P u) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_2864_1_1715 P u)

omit h in
theorem ec91734_2864_1_1719 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1715 P u) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1715 P u) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1715 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_2864_1_1715 P u)

omit h in
theorem ec91734_2864_1_1720 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1715 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1715 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2864_1_1715 P u)

omit h in
theorem ec91734_2864_1_1721 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2864_1_1715 P u)

omit h in
theorem ec91734_2864_1_1722 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2864_1_1715 P u)

omit h in
theorem ec91734_2864_1_1728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1543 P u)) (ec91734_2864_1_1134 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_186 ec91734_2864_1_85) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1550 P u ec91734_2864_1_85 (ec91734_2864_1_1134 P u) (ec91734_2864_1_1473 P u) (ec91734_2864_1_1551 P u)

omit h in
theorem ec91734_2864_1_1729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1543 P u) ec91734_2864_1_85 (ec91734_2864_1_1473 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1548 P u ec91734_2864_1_85 (ec91734_2864_1_1134 P u) (ec91734_2864_1_1473 P u) (ec91734_2864_1_1551 P u)

omit h in
theorem ec91734_2864_1_1731 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1468 P u)) (ec91734_2864_1_789 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_186 ec91734_2864_1_21) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1476 P u ec91734_2864_1_21 (ec91734_2864_1_789 P) (ec91734_2864_1_1217 P u) (ec91734_2864_1_1677 P u)

omit h in
theorem ec91734_2864_1_1732 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1468 P u) ec91734_2864_1_21 (ec91734_2864_1_1217 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1477 P u ec91734_2864_1_21 (ec91734_2864_1_789 P) (ec91734_2864_1_1217 P u) (ec91734_2864_1_1677 P u)

omit h in
theorem ec91734_2864_1_1738 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u) ec91734_2864_1_758 (ec91734_2864_1_1734 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u)

omit h in
theorem ec91734_2864_1_1739 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44272185776902923889400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44272185776902923889400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44272185776902923889400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_758 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u)

omit h in
theorem ec91734_2864_1_1740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44272185776902923889400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44272185776902923889400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44272185776902923889400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u)

omit h in
theorem ec91734_2864_1_1741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44272185776902923889400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44272185776902923889400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44272185776902923889400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_758 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u)

omit h in
theorem ec91734_2864_1_1742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1737 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1737 P u) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_2864_1_1737 P u)

omit h in
theorem ec91734_2864_1_1743 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2864_1_1737 P u)

omit h in
theorem ec91734_2864_1_1744 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1737 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1737 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2864_1_1737 P u)

omit h in
theorem ec91734_2864_1_1745 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1737 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1737 P u) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_2864_1_1737 P u)

omit h in
theorem ec91734_2864_1_1746 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2864_1_1737 P u)

omit h in
theorem ec91734_2864_1_1747 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1737 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1737 P u) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2864_1_1737 P u)

omit h in
theorem ec91734_2864_1_1748 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1737 P u) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1737 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_2864_1_1737 P u)

omit h in
theorem ec91734_2864_1_1749 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1737 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1737 P u) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2864_1_1737 P u)

omit h in
theorem ec91734_2864_1_1752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1564 P u) ec91734_2864_1_85 (ec91734_2864_1_1442 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1578 P u ec91734_2864_1_85 (ec91734_2864_1_1430 P u) (ec91734_2864_1_1442 P u) (ec91734_2864_1_1576 P u)

omit h in
theorem ec91734_2864_1_1753 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1564 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2864_1_1430 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_186 ec91734_2864_1_85) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1575 P u ec91734_2864_1_85 (ec91734_2864_1_1430 P u) (ec91734_2864_1_1442 P u) (ec91734_2864_1_1576 P u)

omit h in
theorem ec91734_2864_1_1757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1593 P u) ec91734_2864_1_85 (ec91734_2864_1_1491 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1596 P u ec91734_2864_1_85 (ec91734_2864_1_1430 P u) (ec91734_2864_1_1491 P u) (ec91734_2864_1_1597 P u)

omit h in
theorem ec91734_2864_1_1759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1468 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2864_1_1134 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_186 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1478 P u (nat_lit 1) (ec91734_2864_1_1134 P u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec91734_2864_1_1732 P u)

omit h in
theorem ec91734_2864_1_1776 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1543 P u) ec91734_2864_1_21 (ec91734_2864_1_1399 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1548 P u ec91734_2864_1_21 (ec91734_2864_1_789 P) (ec91734_2864_1_1399 P u) (ec91734_2864_1_1729 P u)

omit h in
theorem ec91734_2864_1_1777 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1543 P u)) (ec91734_2864_1_789 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_186 ec91734_2864_1_21) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1550 P u ec91734_2864_1_21 (ec91734_2864_1_789 P) (ec91734_2864_1_1399 P u) (ec91734_2864_1_1729 P u)

omit h in
theorem ec91734_2864_1_1778 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u) ec91734_2864_1_85 (ec91734_2864_1_1509 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1636 P u ec91734_2864_1_85 (ec91734_2864_1_1504 P u) (ec91734_2864_1_1509 P u) (ec91734_2864_1_1639 P u)

omit h in
theorem ec91734_2864_1_1780 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1564 P u)) (ec91734_2864_1_170 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_186 ec91734_2864_1_21) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1577 P u ec91734_2864_1_21 (ec91734_2864_1_170 P u) (ec91734_2864_1_1399 P u) (ec91734_2864_1_1752 P u)

omit h in
theorem ec91734_2864_1_1781 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1564 P u) ec91734_2864_1_21 (ec91734_2864_1_1399 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1578 P u ec91734_2864_1_21 (ec91734_2864_1_170 P u) (ec91734_2864_1_1399 P u) (ec91734_2864_1_1752 P u)

omit h in
theorem ec91734_2864_1_1782 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u) ec91734_2864_1_651 (ec91734_2864_1_1610 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1660 P u ec91734_2864_1_651 (ec91734_2864_1_798 P) (ec91734_2864_1_1610 P u) (ec91734_2864_1_1664 P u)

omit h in
theorem ec91734_2864_1_1786 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1593 P u) ec91734_2864_1_21 (ec91734_2864_1_474 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1596 P u ec91734_2864_1_21 (ec91734_2864_1_1464 P u) (ec91734_2864_1_474 P u) (ec91734_2864_1_1757 P u)

omit h in
theorem ec91734_2864_1_1787 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1543 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2864_1_1372 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_186 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1552 P u (nat_lit 1) (ec91734_2864_1_1372 P u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec91734_2864_1_1776 P u)

omit h in
theorem ec91734_2864_1_1788 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1564 P u)) (ec91734_2864_1_1372 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_186 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1577 P u (nat_lit 1) (ec91734_2864_1_1372 P u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec91734_2864_1_1781 P u)

omit h in
theorem ec91734_2864_1_1790 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u) ec91734_2864_1_21 (ec91734_2864_1_474 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1636 P u ec91734_2864_1_21 (ec91734_2864_1_1487 P u) (ec91734_2864_1_474 P u) (ec91734_2864_1_1778 P u)

omit h in
theorem ec91734_2864_1_1798 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 228) ec91734_2864_1_596 (ec91734_2864_1_1710 P u)) (ec91734_2864_1_1430 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_596 ec91734_2864_1_524) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1714 P u ec91734_2864_1_524 (ec91734_2864_1_1430 P u) (ec91734_2864_1_1676 P u) (ec91734_2864_1_1716 P u)

omit h in
theorem ec91734_2864_1_1799 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 228) ec91734_2864_1_596 (ec91734_2864_1_1710 P u) ec91734_2864_1_524 (ec91734_2864_1_1676 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1712 P u ec91734_2864_1_524 (ec91734_2864_1_1430 P u) (ec91734_2864_1_1676 P u) (ec91734_2864_1_1716 P u)

omit h in
theorem ec91734_2864_1_1801 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u) ec91734_2864_1_619 (ec91734_2864_1_1568 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1660 P u ec91734_2864_1_619 (ec91734_2864_1_837 P) (ec91734_2864_1_1568 P u) (ec91734_2864_1_1782 P u)

omit h in
theorem ec91734_2864_1_1802 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u) ec91734_2864_1_698 (ec91734_2864_1_1726 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1740 P u ec91734_2864_1_698 (ec91734_2864_1_798 P) (ec91734_2864_1_1726 P u) (ec91734_2864_1_1738 P u)

omit h in
theorem ec91734_2864_1_1805 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u) ec91734_2864_1_592 (ec91734_2864_1_1547 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1660 P u ec91734_2864_1_592 (ec91734_2864_1_330 P u) (ec91734_2864_1_1547 P u) (ec91734_2864_1_1801 P u)

omit h in
theorem ec91734_2864_1_1807 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1475 P u) (Nat.add ec91734_2864_1_733 ec91734_2864_1_315) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_2864_1_1475 P u) (ec91734_2864_1_1087 P u) (ec91734_2864_1_1134 P u) ec91734_2864_1_733 ec91734_2864_1_315 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec91734_2864_1_1475 P u) (ec91734_2864_1_789 P) (ec91734_2864_1_656 P u) ec91734_2864_1_433 ec91734_2864_1_514 (ec91734_2864_1_1478 P u ec91734_2864_1_21 (ec91734_2864_1_789 P) (ec91734_2864_1_1217 P u) (ec91734_2864_1_1677 P u)) (ec91734_2864_1_1478 P u ec91734_2864_1_85 (ec91734_2864_1_656 P u) (ec91734_2864_1_1391 P u) (ec91734_2864_1_1479 P u))) (ec91734_2864_1_1476 P u (nat_lit 1) (ec91734_2864_1_1134 P u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec91734_2864_1_1732 P u)) (ec91734_2864_1_1086 P u)

omit h in
theorem ec91734_2864_1_1808 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 228) ec91734_2864_1_596 (ec91734_2864_1_1710 P u) ec91734_2864_1_406 (ec91734_2864_1_1586 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1712 P u ec91734_2864_1_406 (ec91734_2864_1_1464 P u) (ec91734_2864_1_1586 P u) (ec91734_2864_1_1799 P u)

omit h in
theorem ec91734_2864_1_1813 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u) ec91734_2864_1_528 (ec91734_2864_1_1506 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1660 P u ec91734_2864_1_528 (ec91734_2864_1_916 P) (ec91734_2864_1_1506 P u) (ec91734_2864_1_1805 P u)

omit h in
theorem ec91734_2864_1_1814 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2864_1_916 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_672 ec91734_2864_1_528) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1662 P u ec91734_2864_1_528 (ec91734_2864_1_916 P) (ec91734_2864_1_1506 P u) (ec91734_2864_1_1805 P u)

omit h in
theorem ec91734_2864_1_1817 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u) ec91734_2864_1_670 (ec91734_2864_1_1690 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1740 P u ec91734_2864_1_670 (ec91734_2864_1_1381 P u) (ec91734_2864_1_1690 P u) (ec91734_2864_1_1802 P u)

omit h in
theorem ec91734_2864_1_1818 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 228) ec91734_2864_1_596 (ec91734_2864_1_1710 P u) ec91734_2864_1_327 (ec91734_2864_1_1559 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1712 P u ec91734_2864_1_327 (ec91734_2864_1_656 P u) (ec91734_2864_1_1559 P u) (ec91734_2864_1_1808 P u)

omit h in
theorem ec91734_2864_1_1819 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u) ec91734_2864_1_378 (ec91734_2864_1_1408 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1660 P u ec91734_2864_1_378 (ec91734_2864_1_945 P) (ec91734_2864_1_1408 P u) (ec91734_2864_1_1813 P u)

omit h in
theorem ec91734_2864_1_1822 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1549 P u) (Nat.add ec91734_2864_1_746 ec91734_2864_1_315) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_2864_1_1549 P u) (ec91734_2864_1_1358 P u) (ec91734_2864_1_1372 P u) ec91734_2864_1_746 ec91734_2864_1_315 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec91734_2864_1_1549 P u) (ec91734_2864_1_1134 P u) (ec91734_2864_1_789 P) ec91734_2864_1_514 ec91734_2864_1_433 (ec91734_2864_1_1552 P u ec91734_2864_1_85 (ec91734_2864_1_1134 P u) (ec91734_2864_1_1473 P u) (ec91734_2864_1_1551 P u)) (ec91734_2864_1_1552 P u ec91734_2864_1_21 (ec91734_2864_1_789 P) (ec91734_2864_1_1399 P u) (ec91734_2864_1_1729 P u))) (ec91734_2864_1_1550 P u (nat_lit 1) (ec91734_2864_1_1372 P u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec91734_2864_1_1776 P u)) (ec91734_2864_1_1357 P u)

omit h in
theorem ec91734_2864_1_1823 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u) ec91734_2864_1_335 (ec91734_2864_1_1352 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1660 P u ec91734_2864_1_335 (ec91734_2864_1_103 P) (ec91734_2864_1_1352 P u) (ec91734_2864_1_1819 P u)

omit h in
theorem ec91734_2864_1_1825 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 228) ec91734_2864_1_596 (ec91734_2864_1_1710 P u) ec91734_2864_1_203 (ec91734_2864_1_1529 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1712 P u ec91734_2864_1_203 (ec91734_2864_1_789 P) (ec91734_2864_1_1529 P u) (ec91734_2864_1_1818 P u)

omit h in
theorem ec91734_2864_1_1826 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 228) ec91734_2864_1_596 (ec91734_2864_1_1710 P u)) (ec91734_2864_1_789 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_596 ec91734_2864_1_203) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1714 P u ec91734_2864_1_203 (ec91734_2864_1_789 P) (ec91734_2864_1_1529 P u) (ec91734_2864_1_1818 P u)

omit h in
theorem ec91734_2864_1_1829 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1574 P u) (Nat.add ec91734_2864_1_680 ec91734_2864_1_500) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_2864_1_1574 P u) (ec91734_2864_1_1407 P u) (ec91734_2864_1_1430 P u) ec91734_2864_1_680 ec91734_2864_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec91734_2864_1_1574 P u) (ec91734_2864_1_170 P u) (ec91734_2864_1_1372 P u) ec91734_2864_1_433 ec91734_2864_1_334 (ec91734_2864_1_1575 P u ec91734_2864_1_21 (ec91734_2864_1_170 P u) (ec91734_2864_1_1399 P u) (ec91734_2864_1_1752 P u)) (ec91734_2864_1_1575 P u (nat_lit 1) (ec91734_2864_1_1372 P u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec91734_2864_1_1781 P u))) (ec91734_2864_1_1577 P u ec91734_2864_1_85 (ec91734_2864_1_1430 P u) (ec91734_2864_1_1442 P u) (ec91734_2864_1_1576 P u)) (ec91734_2864_1_1409 P u)

omit h in
theorem ec91734_2864_1_1830 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u) ec91734_2864_1_199 (ec91734_2864_1_1111 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1660 P u ec91734_2864_1_199 ec91734_2864_1_667 (ec91734_2864_1_1111 P u) (ec91734_2864_1_1823 P u)

omit h in
theorem ec91734_2864_1_1833 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u) ec91734_2864_1_639 (ec91734_2864_1_1682 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1740 P u ec91734_2864_1_639 (ec91734_2864_1_837 P) (ec91734_2864_1_1682 P u) (ec91734_2864_1_1817 P u)

omit h in
theorem ec91734_2864_1_1835 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u) ec91734_2864_1_94 (ec91734_2864_1_982 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1660 P u ec91734_2864_1_94 (ec91734_2864_1_102 P u) (ec91734_2864_1_982 P u) (ec91734_2864_1_1830 P u)

omit h in
theorem ec91734_2864_1_1836 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 228) ec91734_2864_1_596 (ec91734_2864_1_1710 P u) ec91734_2864_1_90 (ec91734_2864_1_1443 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1712 P u ec91734_2864_1_90 (ec91734_2864_1_1134 P u) (ec91734_2864_1_1443 P u) (ec91734_2864_1_1825 P u)

omit h in
theorem ec91734_2864_1_1840 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u) ec91734_2864_1_10 (ec91734_2864_1_797 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1660 P u ec91734_2864_1_10 ec91734_2864_1_134 (ec91734_2864_1_797 P u) (ec91734_2864_1_1835 P u)

omit h in
theorem ec91734_2864_1_1841 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u)) ec91734_2864_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_672 ec91734_2864_1_10) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1661 P u ec91734_2864_1_10 ec91734_2864_1_134 (ec91734_2864_1_797 P u) (ec91734_2864_1_1835 P u)

omit h in
theorem ec91734_2864_1_1842 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 228) ec91734_2864_1_596 (ec91734_2864_1_1710 P u)) (ec91734_2864_1_170 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_596 ec91734_2864_1_25) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1714 P u ec91734_2864_1_25 (ec91734_2864_1_170 P u) (ec91734_2864_1_1398 P u) (ec91734_2864_1_1836 P u)

omit h in
theorem ec91734_2864_1_1843 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 228) ec91734_2864_1_596 (ec91734_2864_1_1710 P u) ec91734_2864_1_25 (ec91734_2864_1_1398 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1712 P u ec91734_2864_1_25 (ec91734_2864_1_170 P u) (ec91734_2864_1_1398 P u) (ec91734_2864_1_1836 P u)

omit h in
theorem ec91734_2864_1_1844 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u) ec91734_2864_1_629 (ec91734_2864_1_1657 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1740 P u ec91734_2864_1_629 (ec91734_2864_1_916 P) (ec91734_2864_1_1657 P u) (ec91734_2864_1_1833 P u)

omit h in
theorem ec91734_2864_1_1845 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2864_1_916 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_758 ec91734_2864_1_629) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1741 P u ec91734_2864_1_629 (ec91734_2864_1_916 P) (ec91734_2864_1_1657 P u) (ec91734_2864_1_1833 P u)

omit h in
theorem ec91734_2864_1_1850 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u) ec91734_2864_1_599 (ec91734_2864_1_1566 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1740 P u ec91734_2864_1_599 (ec91734_2864_1_1440 P u) (ec91734_2864_1_1566 P u) (ec91734_2864_1_1844 P u)

omit h in
theorem ec91734_2864_1_1853 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u) ec91734_2864_1_483 (ec91734_2864_1_1527 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1740 P u ec91734_2864_1_483 (ec91734_2864_1_945 P) (ec91734_2864_1_1527 P u) (ec91734_2864_1_1850 P u)

omit h in
theorem ec91734_2864_1_1855 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u) ec91734_2864_1_363 (ec91734_2864_1_1512 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1740 P u ec91734_2864_1_363 (ec91734_2864_1_103 P) (ec91734_2864_1_1512 P u) (ec91734_2864_1_1853 P u)

omit h in
theorem ec91734_2864_1_1856 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u) ec91734_2864_1_304 (ec91734_2864_1_1463 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1740 P u ec91734_2864_1_304 (ec91734_2864_1_692 P u) (ec91734_2864_1_1463 P u) (ec91734_2864_1_1855 P u)

omit h in
theorem ec91734_2864_1_1858 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u) ec91734_2864_1_179 (ec91734_2864_1_1363 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1740 P u ec91734_2864_1_179 ec91734_2864_1_667 (ec91734_2864_1_1363 P u) (ec91734_2864_1_1856 P u)

omit h in
theorem ec91734_2864_1_1859 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u) ec91734_2864_1_83 (ec91734_2864_1_671 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1740 P u ec91734_2864_1_83 (ec91734_2864_1_1149 P u) (ec91734_2864_1_671 P u) (ec91734_2864_1_1858 P u)

omit h in
theorem ec91734_2864_1_1861 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_2864_1_1381 P u) (ec91734_2864_1_1440 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1080 ec91734_2864_1_1014) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1747 P u (ec91734_2864_1_1381 P u) (ec91734_2864_1_1440 P u) ec91734_2864_1_1080 ec91734_2864_1_1014 (ec91734_2864_1_1741 P u ec91734_2864_1_670 (ec91734_2864_1_1381 P u) (ec91734_2864_1_1690 P u) (ec91734_2864_1_1802 P u)) (ec91734_2864_1_1739 P u ec91734_2864_1_599 (ec91734_2864_1_1440 P u) (ec91734_2864_1_1566 P u) (ec91734_2864_1_1844 P u))

omit h in
theorem ec91734_2864_1_1868 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2864_1_1464 P u) (ec91734_2864_1_1459 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add ec91734_2864_1_791 ec91734_2864_1_1099) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1718 P u (ec91734_2864_1_1464 P u) (ec91734_2864_1_1459 P u) ec91734_2864_1_791 ec91734_2864_1_1099 (ec91734_2864_1_1713 P u ec91734_2864_1_406 (ec91734_2864_1_1464 P u) (ec91734_2864_1_1586 P u) (ec91734_2864_1_1799 P u)) (ec91734_2864_1_1719 P u (ec91734_2864_1_1430 P u) (ec91734_2864_1_170 P u) ec91734_2864_1_824 ec91734_2864_1_641 (ec91734_2864_1_1798 P u) (ec91734_2864_1_1842 P u))

omit h in
theorem ec91734_2864_1_1870 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2864_1_684 P u) (ec91734_2864_1_174 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.add ec91734_2864_1_830 ec91734_2864_1_700) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1669 P u (ec91734_2864_1_174 P u) (ec91734_2864_1_684 P u) ec91734_2864_1_830 ec91734_2864_1_700 (ec91734_2864_1_1671 P u (ec91734_2864_1_102 P u) ec91734_2864_1_796 (nat_lit 2) (ec91734_2864_1_1662 P u ec91734_2864_1_94 (ec91734_2864_1_102 P u) (ec91734_2864_1_982 P u) (ec91734_2864_1_1830 P u))) (ec91734_2864_1_1661 P u (nat_lit 1) (ec91734_2864_1_684 P u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29514790517935282589700)) (ec91734_2864_1_1840 P u))

omit h in
theorem ec91734_2864_1_1873 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add ec91734_2864_1_791 ec91734_2864_1_1099) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1868 P u (ec91734_2864_1_1460 P u)

omit h in
theorem ec91734_2864_1_1875 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) ec91734_2864_1_1518 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.add ec91734_2864_1_1221 ec91734_2864_1_1518) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1672 P u ec91734_2864_1_1221 ec91734_2864_1_1518 Bool.true Bool.false (ec91734_2864_1_1667 P u ec91734_2864_1_708 ec91734_2864_1_221 ec91734_2864_1_864 ec91734_2864_1_783 (ec91734_2864_1_1671 P u ec91734_2864_1_667 ec91734_2864_1_829 (nat_lit 100) (ec91734_2864_1_1662 P u ec91734_2864_1_199 ec91734_2864_1_667 (ec91734_2864_1_1111 P u) (ec91734_2864_1_1823 P u))) (ec91734_2864_1_1668 P u ec91734_2864_1_134 ec91734_2864_1_735 (nat_lit 70) (ec91734_2864_1_1841 P u)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

omit h in
theorem ec91734_2864_1_1877 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2864_1_102 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_758 ec91734_2864_1_16) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1741 P u ec91734_2864_1_16 (ec91734_2864_1_102 P u) ec91734_2864_1_383 (ec91734_2864_1_1859 P u)

omit h in
theorem ec91734_2864_1_1878 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u) ec91734_2864_1_16 ec91734_2864_1_383 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1740 P u ec91734_2864_1_16 (ec91734_2864_1_102 P u) ec91734_2864_1_383 (ec91734_2864_1_1859 P u)

omit h in
theorem ec91734_2864_1_1879 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u)) (ec91734_2864_1_102 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_758 ec91734_2864_1_16) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1739 P u ec91734_2864_1_16 (ec91734_2864_1_102 P u) ec91734_2864_1_383 (ec91734_2864_1_1859 P u)

omit h in
theorem ec91734_2864_1_1881 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1737 P u) ec91734_2864_1_221 ec91734_2864_1_839 → @LT.lt.{0} Real Real.instLT ec91734_2864_1_708 ec91734_2864_1_221 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_939 ec91734_2864_1_839) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1749 P u ec91734_2864_1_708 ec91734_2864_1_221 ec91734_2864_1_939 ec91734_2864_1_839 (ec91734_2864_1_1744 P u ec91734_2864_1_667 ec91734_2864_1_902 (nat_lit 100) (ec91734_2864_1_1741 P u ec91734_2864_1_179 ec91734_2864_1_667 (ec91734_2864_1_1363 P u) (ec91734_2864_1_1856 P u)))

omit h in
theorem ec91734_2864_1_1885 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1737 P u) (ec91734_2864_1_1381 P u) ec91734_2864_1_1079 → @LE.le.{0} Real Real.instLE (ec91734_2864_1_1149 P u) (ec91734_2864_1_1381 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_879 ec91734_2864_1_1079) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1747 P u (ec91734_2864_1_1149 P u) (ec91734_2864_1_1381 P u) ec91734_2864_1_879 ec91734_2864_1_1079 (ec91734_2864_1_1741 P u ec91734_2864_1_83 (ec91734_2864_1_1149 P u) (ec91734_2864_1_671 P u) (ec91734_2864_1_1858 P u))

omit h in
theorem ec91734_2864_1_1888 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2864_1_821 P) (ec91734_2864_1_103 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1113 ec91734_2864_1_962) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1742 P u (ec91734_2864_1_821 P) (ec91734_2864_1_103 P) ec91734_2864_1_1113 ec91734_2864_1_962 (ec91734_2864_1_1744 P u (ec91734_2864_1_798 P) ec91734_2864_1_1100 (nat_lit 2) (ec91734_2864_1_1741 P u ec91734_2864_1_698 (ec91734_2864_1_798 P) (ec91734_2864_1_1726 P u) (ec91734_2864_1_1738 P u))) (ec91734_2864_1_1739 P u ec91734_2864_1_363 (ec91734_2864_1_103 P) (ec91734_2864_1_1512 P u) (ec91734_2864_1_1853 P u))

omit h in
theorem ec91734_2864_1_1891 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1715 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_170 P u) (ec91734_2864_1_1372 P u)) (Nat.add ec91734_2864_1_641 ec91734_2864_1_610) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1719 P u (ec91734_2864_1_170 P u) (ec91734_2864_1_1372 P u) ec91734_2864_1_641 ec91734_2864_1_610 (ec91734_2864_1_1842 P u) (ec91734_2864_1_1714 P u (nat_lit 1) (ec91734_2864_1_1372 P u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 228)) (ec91734_2864_1_1843 P u))

omit h in
theorem ec91734_2864_1_1893 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2864_1_134) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_758 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1741 P u (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44272185776902923889400)) (ec91734_2864_1_1878 P u)

omit h in
theorem ec91734_2864_1_1894 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u)) ec91734_2864_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_758 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1739 P u (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44272185776902923889400)) (ec91734_2864_1_1878 P u)

omit h in
theorem ec91734_2864_1_1895 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1737 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec91734_2864_1_102 P u))) (Nat.mul (nat_lit 4) ec91734_2864_1_845) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1744 P u (ec91734_2864_1_102 P u) ec91734_2864_1_845 (nat_lit 4) (ec91734_2864_1_1877 P u)

omit h in
theorem ec91734_2864_1_1907 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1737 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec91734_2864_1_134) (Nat.mul (nat_lit 70) ec91734_2864_1_790) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1748 P u ec91734_2864_1_134 ec91734_2864_1_790 (nat_lit 70) (ec91734_2864_1_1894 P u)

omit h in
theorem ec91734_2864_1_1908 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1737 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec91734_2864_1_134)) (Nat.mul (nat_lit 18446744073709551616) ec91734_2864_1_795) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1744 P u ec91734_2864_1_134 ec91734_2864_1_795 (nat_lit 18446744073709551616) (ec91734_2864_1_1893 P u)

omit h in
theorem ec91734_2864_1_1912 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1737 P u) (ec91734_2864_1_692 P u) ec91734_2864_1_931 → @Eq.{1} Real (ec91734_2864_1_692 P u) (ec91734_2864_1_188 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_862 ec91734_2864_1_931) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1745 P u (ec91734_2864_1_188 P u) (ec91734_2864_1_692 P u) ec91734_2864_1_862 ec91734_2864_1_931 (ec91734_2864_1_1895 P u)

omit h in
theorem ec91734_2864_1_1915 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2864_1_1134 P u) (ec91734_2864_1_1087 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add ec91734_2864_1_675 ec91734_2864_1_1098) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1718 P u (ec91734_2864_1_1134 P u) (ec91734_2864_1_1087 P u) ec91734_2864_1_675 ec91734_2864_1_1098 (ec91734_2864_1_1713 P u ec91734_2864_1_90 (ec91734_2864_1_1134 P u) (ec91734_2864_1_1443 P u) (ec91734_2864_1_1825 P u)) (ec91734_2864_1_1719 P u (ec91734_2864_1_789 P) (ec91734_2864_1_656 P u) ec91734_2864_1_696 ec91734_2864_1_737 (ec91734_2864_1_1826 P u) (ec91734_2864_1_1714 P u ec91734_2864_1_327 (ec91734_2864_1_656 P u) (ec91734_2864_1_1559 P u) (ec91734_2864_1_1808 P u)))

omit h in
theorem ec91734_2864_1_1918 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add ec91734_2864_1_675 ec91734_2864_1_1098) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1915 P u (ec91734_2864_1_1086 P u)

omit h in
theorem ec91734_2864_1_1920 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2864_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add (nat_lit 0) ec91734_2864_1_790) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1749 P u OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2864_1_134 (nat_lit 0) ec91734_2864_1_790 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2864_1_1737 P u)) (ec91734_2864_1_1894 P u)

omit h in
theorem ec91734_2864_1_1921 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add (nat_lit 0) ec91734_2864_1_790) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1920 P u OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit h in
theorem ec91734_2864_1_1925 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1737 P u) (ec91734_2864_1_940 P) ec91734_2864_1_1034 → @LT.lt.{0} Real Real.instLT ec91734_2864_1_227 (ec91734_2864_1_940 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_822 ec91734_2864_1_1034) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1749 P u ec91734_2864_1_227 (ec91734_2864_1_940 P) ec91734_2864_1_822 ec91734_2864_1_1034 (ec91734_2864_1_1908 P u)

omit h in
theorem ec91734_2864_1_1929 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2864_1_945 P) (ec91734_2864_1_916 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1034 ec91734_2864_1_991) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1745 P u (ec91734_2864_1_916 P) (ec91734_2864_1_945 P) ec91734_2864_1_1034 ec91734_2864_1_991 (ec91734_2864_1_1845 P u) (ec91734_2864_1_1739 P u ec91734_2864_1_483 (ec91734_2864_1_945 P) (ec91734_2864_1_1527 P u) (ec91734_2864_1_1850 P u))

omit h in
theorem ec91734_2864_1_1931 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.mul (Nat.succ (nat_lit 3)) ec91734_2864_1_1288) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1721 P u ec91734_2864_1_1288 Bool.false (nat_lit 3) (ec91734_2864_1_1918 P u)

omit h in
theorem ec91734_2864_1_1934 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.mul (Nat.succ (nat_lit 11068046444225730969389)) ec91734_2864_1_833) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1746 P u ec91734_2864_1_833 Bool.true (nat_lit 11068046444225730969389) (ec91734_2864_1_1921 P u)

omit h in
theorem ec91734_2864_1_1935 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 29514790517935282589700) ec91734_2864_1_672 (Nat.add (Nat.add ec91734_2864_1_1644 ec91734_2864_1_1675) (Nat.mul (Nat.succ n) (Nat.add (ec91734_2864_1_690 (nat_lit 1)) (Nat.add ec91734_2864_1_955 ec91734_2864_1_872))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u)) (Nat.add ec91734_2864_1_1644 ec91734_2864_1_1675) Bool.true → @LT.lt.{0} Real Real.instLT (ec91734_2864_1_901 P u) (ec91734_2864_1_684 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u) (Nat.add ec91734_2864_1_1644 ec91734_2864_1_1675) (ec91734_2864_1_901 P u) (ec91734_2864_1_684 P u) (Nat.add ec91734_2864_1_955 ec91734_2864_1_872) (ec91734_2864_1_690 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_2864_1_1663 P u) (ec91734_2864_1_330 P u) ec91734_2864_1_712 ec91734_2864_1_955 ec91734_2864_1_872 (ec91734_2864_1_1661 P u ec91734_2864_1_592 (ec91734_2864_1_330 P u) (ec91734_2864_1_1547 P u) (ec91734_2864_1_1801 P u)) (ec91734_2864_1_1668 P u ec91734_2864_1_667 ec91734_2864_1_842 (nat_lit 2) (ec91734_2864_1_1661 P u ec91734_2864_1_199 ec91734_2864_1_667 (ec91734_2864_1_1111 P u) (ec91734_2864_1_1823 P u)))) (ec91734_2864_1_1662 P u (nat_lit 1) (ec91734_2864_1_684 P u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29514790517935282589700)) (ec91734_2864_1_1840 P u))

omit h in
theorem ec91734_2864_1_1936 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 29514790517935282589700) ec91734_2864_1_672 (Nat.add (Nat.add ec91734_2864_1_1644 ec91734_2864_1_1675) (Nat.mul (Nat.succ (nat_lit 49)) (Nat.add (ec91734_2864_1_690 (nat_lit 1)) (Nat.add ec91734_2864_1_955 ec91734_2864_1_872))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u)) (Nat.add ec91734_2864_1_1644 ec91734_2864_1_1675) Bool.true → @LT.lt.{0} Real Real.instLT (ec91734_2864_1_901 P u) (ec91734_2864_1_684 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1935 P u (nat_lit 49)

omit h in
theorem ec91734_2864_1_1937 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790517935282589700) ec91734_2864_1_672 (ec91734_2864_1_1645 P u)) (Nat.add ec91734_2864_1_1644 ec91734_2864_1_1675) Bool.true → @LT.lt.{0} Real Real.instLT (ec91734_2864_1_901 P u) (ec91734_2864_1_684 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1936 P u (@Eq.refl.{1} Bool Bool.true)

omit h in
theorem ec91734_2864_1_1940 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2864_1_1430 P u) (ec91734_2864_1_1407 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add ec91734_2864_1_827 ec91734_2864_1_971) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1718 P u (ec91734_2864_1_1430 P u) (ec91734_2864_1_1407 P u) ec91734_2864_1_827 ec91734_2864_1_971 (ec91734_2864_1_1713 P u ec91734_2864_1_524 (ec91734_2864_1_1430 P u) (ec91734_2864_1_1676 P u) (ec91734_2864_1_1716 P u)) (ec91734_2864_1_1891 P u)

omit h in
theorem ec91734_2864_1_1942 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add ec91734_2864_1_827 ec91734_2864_1_971) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1940 P u (ec91734_2864_1_1409 P u)

omit h in
theorem ec91734_2864_1_1946 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) ec91734_2864_1_1197 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add ec91734_2864_1_1305 ec91734_2864_1_1197) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1722 P u ec91734_2864_1_1305 ec91734_2864_1_1197 Bool.false Bool.true (ec91734_2864_1_1931 P u)

omit h in
theorem ec91734_2864_1_1951 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_2864_1_1149 P u) (ec91734_2864_1_1381 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_879 ec91734_2864_1_1079) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1885 P u (ec91734_2864_1_1739 P u ec91734_2864_1_670 (ec91734_2864_1_1381 P u) (ec91734_2864_1_1690 P u) (ec91734_2864_1_1802 P u))

omit h in
theorem ec91734_2864_1_1955 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) ec91734_2864_1_1274 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_886 ec91734_2864_1_1274) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1743 P u ec91734_2864_1_886 ec91734_2864_1_1274 Bool.true Bool.true (ec91734_2864_1_1934 P u)

omit h in
theorem ec91734_2864_1_1956 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.mul (Nat.succ (nat_lit 3)) ec91734_2864_1_1269) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1721 P u ec91734_2864_1_1269 Bool.false (nat_lit 3) (ec91734_2864_1_1942 P u)

omit h in
theorem ec91734_2864_1_1957 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2864_1_944 P) (ec91734_2864_1_103 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_968 ec91734_2864_1_1062) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1745 P u (ec91734_2864_1_103 P) (ec91734_2864_1_944 P) ec91734_2864_1_968 ec91734_2864_1_1062 (ec91734_2864_1_1741 P u ec91734_2864_1_363 (ec91734_2864_1_103 P) (ec91734_2864_1_1512 P u) (ec91734_2864_1_1853 P u)) (ec91734_2864_1_1748 P u (ec91734_2864_1_916 P) ec91734_2864_1_1041 (nat_lit 20) (ec91734_2864_1_1739 P u ec91734_2864_1_629 (ec91734_2864_1_916 P) (ec91734_2864_1_1657 P u) (ec91734_2864_1_1833 P u)))

omit h in
theorem ec91734_2864_1_1968 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) ec91734_2864_1_1258 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add ec91734_2864_1_1286 ec91734_2864_1_1258) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1722 P u ec91734_2864_1_1286 ec91734_2864_1_1258 Bool.false Bool.false (ec91734_2864_1_1956 P u)

omit h in
theorem ec91734_2864_1_1971 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1737 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_837 P) ec91734_2864_1_706) (Nat.add ec91734_2864_1_1067 ec91734_2864_1_928) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_2864_1_1737 P u) (ec91734_2864_1_837 P) ec91734_2864_1_706 ec91734_2864_1_1067 ec91734_2864_1_928 (ec91734_2864_1_1739 P u ec91734_2864_1_639 (ec91734_2864_1_837 P) (ec91734_2864_1_1682 P u) (ec91734_2864_1_1817 P u)) (ec91734_2864_1_1748 P u ec91734_2864_1_667 ec91734_2864_1_904 (nat_lit 3) (ec91734_2864_1_1739 P u ec91734_2864_1_179 ec91734_2864_1_667 (ec91734_2864_1_1363 P u) (ec91734_2864_1_1856 P u)))

omit h in
theorem ec91734_2864_1_1976 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2864_1_1372 P u) (ec91734_2864_1_1358 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add ec91734_2864_1_615 ec91734_2864_1_1056) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1718 P u (ec91734_2864_1_1372 P u) (ec91734_2864_1_1358 P u) ec91734_2864_1_615 ec91734_2864_1_1056 (ec91734_2864_1_1713 P u (nat_lit 1) (ec91734_2864_1_1372 P u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 228)) (ec91734_2864_1_1843 P u)) (ec91734_2864_1_1719 P u (ec91734_2864_1_1134 P u) (ec91734_2864_1_789 P) ec91734_2864_1_674 ec91734_2864_1_696 (ec91734_2864_1_1714 P u ec91734_2864_1_90 (ec91734_2864_1_1134 P u) (ec91734_2864_1_1443 P u) (ec91734_2864_1_1825 P u)) (ec91734_2864_1_1826 P u))

omit h in
theorem ec91734_2864_1_1978 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add ec91734_2864_1_615 ec91734_2864_1_1056) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1976 P u (ec91734_2864_1_1357 P u)

omit h in
theorem ec91734_2864_1_1987 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.mul (Nat.succ (nat_lit 3)) ec91734_2864_1_1241) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1721 P u ec91734_2864_1_1241 Bool.false (nat_lit 3) (ec91734_2864_1_1978 P u)

omit h in
theorem ec91734_2864_1_1994 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2864_1_1440 P u)) (ec91734_2864_1_770 ec91734_2864_1_599) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 44272185776902923889400) ec91734_2864_1_758 (Nat.add (Nat.add ec91734_2864_1_1692 ec91734_2864_1_1711) (Nat.mul (Nat.succ n) (Nat.add (ec91734_2864_1_770 ec91734_2864_1_599) (Nat.add ec91734_2864_1_1067 ec91734_2864_1_928))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u)) (Nat.add ec91734_2864_1_1692 ec91734_2864_1_1711) Bool.true → @LT.lt.{0} Real Real.instLT (ec91734_2864_1_1126 P) (ec91734_2864_1_1440 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u) (Nat.add ec91734_2864_1_1692 ec91734_2864_1_1711) (ec91734_2864_1_1126 P) (ec91734_2864_1_1440 P u) (Nat.add ec91734_2864_1_1067 ec91734_2864_1_928) (ec91734_2864_1_770 ec91734_2864_1_599) (ec91734_2864_1_1971 P u)

omit h in
theorem ec91734_2864_1_2007 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT ec91734_2864_1_227 (ec91734_2864_1_940 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_822 ec91734_2864_1_1034) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1925 P u (ec91734_2864_1_1845 P u)

omit h in
theorem ec91734_2864_1_2013 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_2864_1_945 P) (ec91734_2864_1_102 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_999 ec91734_2864_1_835) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1747 P u (ec91734_2864_1_945 P) (ec91734_2864_1_102 P u) ec91734_2864_1_999 ec91734_2864_1_835 (ec91734_2864_1_1741 P u ec91734_2864_1_483 (ec91734_2864_1_945 P) (ec91734_2864_1_1527 P u) (ec91734_2864_1_1850 P u)) (ec91734_2864_1_1879 P u)

omit h in
theorem ec91734_2864_1_2024 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_2864_1_692 P u) (ec91734_2864_1_1149 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_936 ec91734_2864_1_869) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1747 P u (ec91734_2864_1_692 P u) (ec91734_2864_1_1149 P u) ec91734_2864_1_936 ec91734_2864_1_869 (ec91734_2864_1_1741 P u ec91734_2864_1_304 (ec91734_2864_1_692 P u) (ec91734_2864_1_1463 P u) (ec91734_2864_1_1855 P u)) (ec91734_2864_1_1739 P u ec91734_2864_1_83 (ec91734_2864_1_1149 P u) (ec91734_2864_1_671 P u) (ec91734_2864_1_1858 P u))

omit h in
theorem ec91734_2864_1_2036 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2864_1_692 P u) (ec91734_2864_1_188 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_862 ec91734_2864_1_931) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1912 P u (ec91734_2864_1_1739 P u ec91734_2864_1_304 (ec91734_2864_1_692 P u) (ec91734_2864_1_1463 P u) (ec91734_2864_1_1855 P u))

omit h in
theorem ec91734_2864_1_2062 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT ec91734_2864_1_708 ec91734_2864_1_221 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_939 ec91734_2864_1_839) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1881 P u (ec91734_2864_1_1907 P u)

omit h in
theorem ec91734_2864_1_2063 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_939 ec91734_2864_1_839) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2062 P u OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit h in
theorem ec91734_2864_1_2066 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 44272185776902923889400) ec91734_2864_1_758 (Nat.add (Nat.add ec91734_2864_1_1692 ec91734_2864_1_1711) (Nat.mul (Nat.succ n) (Nat.add (ec91734_2864_1_770 ec91734_2864_1_599) (Nat.add ec91734_2864_1_1067 ec91734_2864_1_928))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u)) (Nat.add ec91734_2864_1_1692 ec91734_2864_1_1711) Bool.true → @LT.lt.{0} Real Real.instLT (ec91734_2864_1_1126 P) (ec91734_2864_1_1440 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1994 P u (ec91734_2864_1_1741 P u ec91734_2864_1_599 (ec91734_2864_1_1440 P u) (ec91734_2864_1_1566 P u) (ec91734_2864_1_1844 P u))

omit h in
theorem ec91734_2864_1_2067 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 44272185776902923889400) ec91734_2864_1_758 (Nat.add (Nat.add ec91734_2864_1_1692 ec91734_2864_1_1711) (Nat.mul (Nat.succ (nat_lit 99)) (Nat.add (ec91734_2864_1_770 ec91734_2864_1_599) (Nat.add ec91734_2864_1_1067 ec91734_2864_1_928))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u)) (Nat.add ec91734_2864_1_1692 ec91734_2864_1_1711) Bool.true → @LT.lt.{0} Real Real.instLT (ec91734_2864_1_1126 P) (ec91734_2864_1_1440 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2066 P u (nat_lit 99)

omit h in
theorem ec91734_2864_1_2068 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44272185776902923889400) ec91734_2864_1_758 (ec91734_2864_1_1734 P u)) (Nat.add ec91734_2864_1_1692 ec91734_2864_1_1711) Bool.true → @LT.lt.{0} Real Real.instLT (ec91734_2864_1_1126 P) (ec91734_2864_1_1440 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2067 P u (@Eq.refl.{1} Bool Bool.true)

omit h in
theorem ec91734_2864_1_2075 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.mul (Nat.succ (nat_lit 2)) ec91734_2864_1_1255) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1746 P u ec91734_2864_1_1255 Bool.true (nat_lit 2) (ec91734_2864_1_2063 P u)

omit h in
theorem ec91734_2864_1_2128 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add ec91734_2864_1_1286 ec91734_2864_1_1258) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1968 P u (ec91734_2864_1_1987 P u)

omit h in
theorem ec91734_2864_1_2135 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) ec91734_2864_1_1489 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add ec91734_2864_1_1495 ec91734_2864_1_1489) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1722 P u ec91734_2864_1_1495 ec91734_2864_1_1489 Bool.false Bool.true (ec91734_2864_1_2128 P u)

omit h in
theorem ec91734_2864_1_2153 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_886 ec91734_2864_1_1274) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1955 P u (ec91734_2864_1_2075 P u)

omit h in
theorem ec91734_2864_1_2241 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_186 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1635 P u

omit h in
theorem ec91734_2864_1_2243 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1653 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1653 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1653 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1656 P u

omit h in
theorem ec91734_2864_1_2247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1653 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1653 P u) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1653 P u) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1655 P u

omit h in
theorem ec91734_2864_1_2251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u) ec91734_2864_1_186 (ec91734_2864_1_1621 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1639 P u

omit h in
theorem ec91734_2864_1_2253 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u) ec91734_2864_1_21 (ec91734_2864_1_474 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1790 P u

omit h in
theorem ec91734_2864_1_2256 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u) ec91734_2864_1_85 (ec91734_2864_1_1509 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1778 P u

omit h in
theorem ec91734_2864_1_2257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_186 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1638 P u

omit h in
theorem ec91734_2864_1_2259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec91734_2864_1_276 (ec91734_2864_1_1649 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec91734_2864_1_276 (ec91734_2864_1_1649 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_276 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1652 P u

omit h in
theorem ec91734_2864_1_2261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), Not (@LE.le.{0} Real Real.instLE (ec91734_2864_1_1504 P u) (ec91734_2864_1_661 P u)) → @LT.lt.{0} Real Real.instLT (ec91734_2864_1_2246 P u) (ec91734_2864_1_2242 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec91734_2864_1_1504 P u) (ec91734_2864_1_661 P u))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec91734_2864_1_2242 P u) (ec91734_2864_1_2246 P u) h

omit h in
theorem ec91734_2864_1_2263 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), Not (@LE.le.{0} Real Real.instLE (ec91734_2864_1_1504 P u) (ec91734_2864_1_661 P u)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_2242 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec91734_2864_1_1504 P u) (ec91734_2864_1_661 P u))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_2246 P u) (ec91734_2864_1_2242 P u) (ec91734_2864_1_72 P u ec91734_2864_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1 (ec91734_2864_1_2261 P u h)

omit h in
theorem ec91734_2864_1_2266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_186 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2241 P u

omit h in
theorem ec91734_2864_1_2271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_186 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2257 P u

omit h in
theorem ec91734_2864_1_2272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u) ec91734_2864_1_21 (ec91734_2864_1_474 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2253 P u

omit h in
theorem ec91734_2864_1_2274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u) ec91734_2864_1_85 (ec91734_2864_1_1509 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2256 P u

omit h in
theorem ec91734_2864_1_2275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_2864_1_186 (ec91734_2864_1_1621 P u) ec91734_2864_1_186 (ec91734_2864_1_1621 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2251 P u

omit h in
theorem ec91734_2864_1_2280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1653 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1653 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1653 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2243 P u

omit h in
theorem ec91734_2864_1_2283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1653 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1653 P u) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1653 P u) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2247 P u

omit h in
theorem ec91734_2864_1_2285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec91734_2864_1_276 (ec91734_2864_1_1649 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec91734_2864_1_276 (ec91734_2864_1_1649 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_276 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2259 P u

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


