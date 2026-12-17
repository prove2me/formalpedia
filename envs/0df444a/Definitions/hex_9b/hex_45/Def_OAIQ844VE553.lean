-- Prove2me | Definitions.hex_9b.hex_45.Def_OAIQ844VE553
-- name    : OAIQ844VE553
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T05:38:43.015935+00:00
-- url     : https://prove2.me/theorems/9b45c47a-0238-5fc9-84b4-460df70b6902
-- title:
--   Definitions bundle OAIQ844VE553 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 526 declarations of OpenAI's Lean: 207 definitions and 319 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1033`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1050`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1056`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1061`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1065`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1085`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1090`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1093`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1096`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1098`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1157`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1171`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1187`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1238`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1244`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1263`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1271`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1290`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1302`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1325`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1357`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_160`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_205`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_206`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_230`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_281`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_301`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_320`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_327`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_329`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_341`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_344`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_352`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_392`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_396` and 167 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ElementaryTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ElementaryTransport.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE528`, `OAIQ844VE530`, `OAIQ844VE531`, `OAIQ844VE532`, `OAIQ844VE533`, `OAIQ844VE535`, `OAIQ844VE536`, `OAIQ844VE537` and `OAIQ844VE538` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE561` and `OAIQ844VE562`.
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
import Definitions.hex_b6.hex_8f.Def_OAIQ844VE530
import Definitions.hex_b6.hex_13.Def_OAIQ844VE531
import Definitions.hex_2a.hex_78.Def_OAIQ844VE532
import Definitions.hex_0a.hex_67.Def_OAIQ844VE533
import Definitions.hex_ed.hex_82.Def_OAIQ844VE535
import Definitions.hex_0b.hex_07.Def_OAIQ844VE536
import Definitions.hex_f8.hex_8f.Def_OAIQ844VE537
import Definitions.hex_aa.hex_0c.Def_OAIQ844VE538

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ElementaryTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec82752_1634_1_60 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec82752_1634_1_11 P).1

theorem ec82752_1634_1_74 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) {a₁ a₂ : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P} (f : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → Prop), @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @ec82752_1634_1_49 P Prop

@[reducible] noncomputable def ec82752_1634_1_160 :
    Nat :=
  ec82752_1634_1_114 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_205 :
    Nat :=
  Nat.add (nat_lit 0) ec82752_1634_1_136

@[reducible] noncomputable def ec82752_1634_1_206 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec82752_1634_1_160

@[reducible] noncomputable def ec82752_1634_1_230 :
    Nat :=
  ec82752_1634_1_118 ec82752_1634_1_31

theorem ec82752_1634_1_246 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) {a₁ a₂ : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P} (f : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) a₁ a₂ → @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (f a₁) (f a₂) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @ec82752_1634_1_49 P (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P)

@[reducible] noncomputable def ec82752_1634_1_281 :
    Nat :=
  ec82752_1634_1_251 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_301 :
    Nat :=
  Nat.mul (nat_lit 20493) ec82752_1634_1_229

@[reducible] noncomputable def ec82752_1634_1_320 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec82752_1634_1_205

@[reducible] noncomputable def ec82752_1634_1_327 :
    Nat :=
  ec82752_1634_1_250 ec82752_1634_1_0

@[reducible] noncomputable def ec82752_1634_1_329 :
    Nat :=
  Nat.mul (nat_lit 61479) ec82752_1634_1_307

@[reducible] noncomputable def ec82752_1634_1_341 :
    Nat :=
  Nat.mul (nat_lit 69) ec82752_1634_1_307

@[reducible] noncomputable def ec82752_1634_1_344 :
    Nat :=
  Nat.mul (nat_lit 100) ec82752_1634_1_298

@[reducible] noncomputable def ec82752_1634_1_352 :
    Nat :=
  Nat.mul (nat_lit 594) ec82752_1634_1_278

@[reducible] noncomputable def ec82752_1634_1_392 :
    Nat :=
  Nat.mul (nat_lit 256) ec82752_1634_1_356

@[reducible] noncomputable def ec82752_1634_1_396 :
    Nat :=
  ec82752_1634_1_251 ec82752_1634_1_95

@[reducible] noncomputable def ec82752_1634_1_410 :
    Nat :=
  Nat.mul (nat_lit 100) ec82752_1634_1_383

@[reducible] noncomputable def ec82752_1634_1_413 :
    Nat :=
  Nat.mul (nat_lit 6) ec82752_1634_1_389

@[reducible] noncomputable def ec82752_1634_1_432 :
    Nat :=
  Nat.add ec82752_1634_1_206 ec82752_1634_1_230

@[reducible] noncomputable def ec82752_1634_1_440 :
    Nat :=
  Nat.mul (nat_lit 6400) ec82752_1634_1_408

@[reducible] noncomputable def ec82752_1634_1_445 :
    Nat :=
  Nat.mul (nat_lit 10) ec82752_1634_1_404

@[reducible] noncomputable def ec82752_1634_1_502 :
    Nat :=
  Nat.add ec82752_1634_1_281 ec82752_1634_1_327

@[reducible] noncomputable def ec82752_1634_1_517 :
    Nat :=
  ec82752_1634_1_318 ec82752_1634_1_344

@[reducible] noncomputable def ec82752_1634_1_523 :
    Nat :=
  Nat.add ec82752_1634_1_301 ec82752_1634_1_381

@[reducible] noncomputable def ec82752_1634_1_536 :
    Nat :=
  ec82752_1634_1_401 ec82752_1634_1_295

@[reducible] noncomputable def ec82752_1634_1_546 :
    Nat :=
  ec82752_1634_1_58 ec82752_1634_1_517

@[reducible] noncomputable def ec82752_1634_1_555 :
    Nat :=
  ec82752_1634_1_40 ec82752_1634_1_502

@[reducible] noncomputable def ec82752_1634_1_565 :
    Nat :=
  Nat.add ec82752_1634_1_352 ec82752_1634_1_392

@[reducible] noncomputable def ec82752_1634_1_567 :
    Nat :=
  ec82752_1634_1_554 (nat_lit 1)

theorem ec82752_1634_1_581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec82752_1634_1_547 P))) (ec82752_1634_1_547 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec82752_1634_1_570 P).2

@[reducible] noncomputable def ec82752_1634_1_584 :
    Nat :=
  ec82752_1634_1_44 ec82752_1634_1_523

@[reducible] noncomputable def ec82752_1634_1_585 :
    Nat :=
  ec82752_1634_1_38 ec82752_1634_1_536

@[reducible] noncomputable def ec82752_1634_1_594 :
    Nat :=
  Nat.add (nat_lit 0) ec82752_1634_1_567

@[reducible] noncomputable def ec82752_1634_1_599 :
    Nat :=
  ec82752_1634_1_554 ec82752_1634_1_19

@[reducible] noncomputable def ec82752_1634_1_606 :
    Nat :=
  ec82752_1634_1_367 ec82752_1634_1_406

@[reducible] noncomputable def ec82752_1634_1_609 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec82752_1634_1_567

@[reducible] noncomputable def ec82752_1634_1_612 :
    Nat :=
  ec82752_1634_1_551 ec82752_1634_1_19

@[reducible] noncomputable def ec82752_1634_1_618 :
    Nat :=
  Nat.add ec82752_1634_1_341 ec82752_1634_1_410

@[reducible] noncomputable def ec82752_1634_1_629 :
    Nat :=
  ec82752_1634_1_7 ec82752_1634_1_565

theorem ec82752_1634_1_635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec82752_1634_1_596 P))) (ec82752_1634_1_596 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec82752_1634_1_620 P).2

@[reducible] noncomputable def ec82752_1634_1_640 :
    Nat :=
  ec82752_1634_1_551 ec82752_1634_1_96

@[reducible] noncomputable def ec82752_1634_1_641 :
    Nat :=
  Nat.add ec82752_1634_1_329 ec82752_1634_1_440

@[reducible] noncomputable def ec82752_1634_1_653 :
    Nat :=
  Nat.add ec82752_1634_1_445 ec82752_1634_1_347

@[reducible] noncomputable def ec82752_1634_1_657 :
    Nat :=
  ec82752_1634_1_14 ec82752_1634_1_606

@[reducible] noncomputable def ec82752_1634_1_658 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3487146526659951110366267637759)) ec82752_1634_1_594

@[reducible] noncomputable def ec82752_1634_1_661 :
    Nat :=
  ec82752_1634_1_55 ec82752_1634_1_618

@[reducible] noncomputable def ec82752_1634_1_687 :
    Nat :=
  Nat.add ec82752_1634_1_413 ec82752_1634_1_416

@[reducible] noncomputable def ec82752_1634_1_689 :
    Nat :=
  ec82752_1634_1_7 ec82752_1634_1_641

@[reducible] noncomputable def ec82752_1634_1_691 :
    Nat :=
  ec82752_1634_1_13 ec82752_1634_1_653

@[reducible] noncomputable def ec82752_1634_1_710 :
    Nat :=
  ec82752_1634_1_554 ec82752_1634_1_241

@[reducible] noncomputable def ec82752_1634_1_721 :
    Nat :=
  ec82752_1634_1_554 ec82752_1634_1_315

@[reducible] noncomputable def ec82752_1634_1_724 :
    Nat :=
  ec82752_1634_1_551 ec82752_1634_1_315

theorem ec82752_1634_1_739 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_1634_1_130 ec82752_1634_1_602 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec82752_1634_1_130 ec82752_1634_1_602) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_130 d) :=
  ec82752_1634_1_226 ec82752_1634_1_602

theorem ec82752_1634_1_741 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_1634_1_130 ec82752_1634_1_602 ec82752_1634_1_130 ec82752_1634_1_602 :=
  ec82752_1634_1_243 ec82752_1634_1_602

theorem ec82752_1634_1_743 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_1634_1_130 ec82752_1634_1_602 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec82752_1634_1_130 ec82752_1634_1_602) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_130 d) :=
  ec82752_1634_1_202 ec82752_1634_1_602

theorem ec82752_1634_1_745 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_1634_1_130 ec82752_1634_1_602 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_1634_1_130 ec82752_1634_1_602 d t :=
  ec82752_1634_1_221 ec82752_1634_1_602

@[reducible] noncomputable def ec82752_1634_1_760 :
    Nat :=
  Nat.mul (nat_lit 10000) ec82752_1634_1_724

@[reducible] noncomputable def ec82752_1634_1_767 :
    Nat :=
  ec82752_1634_1_554 ec82752_1634_1_363

@[reducible] noncomputable def ec82752_1634_1_769 :
    Nat :=
  ec82752_1634_1_551 ec82752_1634_1_363

@[reducible] noncomputable def ec82752_1634_1_771 :
    Nat :=
  Nat.mul (nat_lit 385) ec82752_1634_1_721

@[reducible] noncomputable def ec82752_1634_1_779 :
    Nat :=
  Nat.mul (nat_lit 65536) ec82752_1634_1_769

@[reducible] noncomputable def ec82752_1634_1_798 :
    Nat :=
  ec82752_1634_1_554 ec82752_1634_1_386

@[reducible] noncomputable def ec82752_1634_1_800 :
    Nat :=
  ec82752_1634_1_551 ec82752_1634_1_386

theorem ec82752_1634_1_802 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_669 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_669 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_148 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_211 (ec82752_1634_1_669 P)

theorem ec82752_1634_1_813 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_669 P) ec82752_1634_1_148 (ec82752_1634_1_669 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_214 (ec82752_1634_1_669 P)

theorem ec82752_1634_1_817 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_669 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_669 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_148 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_209 (ec82752_1634_1_669 P)

theorem ec82752_1634_1_820 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_669 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_669 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_232 (ec82752_1634_1_669 P)

@[reducible] noncomputable def ec82752_1634_1_829 :
    Nat :=
  Nat.mul (nat_lit 300) ec82752_1634_1_800

@[reducible] noncomputable def ec82752_1634_1_839 :
    Nat :=
  ec82752_1634_1_551 ec82752_1634_1_407

@[reducible] noncomputable def ec82752_1634_1_842 :
    Nat :=
  ec82752_1634_1_554 ec82752_1634_1_407

@[reducible] noncomputable def ec82752_1634_1_846 :
    Nat :=
  ec82752_1634_1_551 ec82752_1634_1_433

@[reducible] noncomputable def ec82752_1634_1_853 :
    Nat :=
  ec82752_1634_1_554 ec82752_1634_1_433

@[reducible] noncomputable def ec82752_1634_1_869 :
    Nat :=
  ec82752_1634_1_551 ec82752_1634_1_465

@[reducible] noncomputable def ec82752_1634_1_873 :
    Nat :=
  Nat.add ec82752_1634_1_687 ec82752_1634_1_332

@[reducible] noncomputable def ec82752_1634_1_877 :
    Nat :=
  ec82752_1634_1_554 ec82752_1634_1_465

@[reducible] noncomputable def ec82752_1634_1_888 :
    Nat :=
  ec82752_1634_1_554 ec82752_1634_1_487

@[reducible] noncomputable def ec82752_1634_1_892 :
    Nat :=
  Nat.add ec82752_1634_1_657 ec82752_1634_1_400

@[reducible] noncomputable def ec82752_1634_1_896 :
    Nat :=
  ec82752_1634_1_32 ec82752_1634_1_873

@[reducible] noncomputable def ec82752_1634_1_903 :
    Nat :=
  ec82752_1634_1_554 ec82752_1634_1_516

@[reducible] noncomputable def ec82752_1634_1_908 :
    Nat :=
  ec82752_1634_1_551 ec82752_1634_1_516

@[reducible] noncomputable def ec82752_1634_1_914 :
    Nat :=
  ec82752_1634_1_436 ec82752_1634_1_691

theorem ec82752_1634_1_919 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_1634_1_233 ec82752_1634_1_808 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec82752_1634_1_233 ec82752_1634_1_808) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_233 d) :=
  ec82752_1634_1_273 ec82752_1634_1_808

theorem ec82752_1634_1_922 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_1634_1_233 ec82752_1634_1_808 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec82752_1634_1_233 ec82752_1634_1_808) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_233 d) :=
  ec82752_1634_1_303 ec82752_1634_1_808

theorem ec82752_1634_1_925 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_1634_1_233 ec82752_1634_1_808 ec82752_1634_1_233 ec82752_1634_1_808 :=
  ec82752_1634_1_264 ec82752_1634_1_808

theorem ec82752_1634_1_927 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_1634_1_233 ec82752_1634_1_808 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_1634_1_233 ec82752_1634_1_808 d t :=
  ec82752_1634_1_288 ec82752_1634_1_808

theorem ec82752_1634_1_939 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_1634_1_147 ec82752_1634_1_860 ec82752_1634_1_147 ec82752_1634_1_860 :=
  ec82752_1634_1_203 ec82752_1634_1_860

theorem ec82752_1634_1_946 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_1634_1_147 ec82752_1634_1_860 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_1634_1_147 ec82752_1634_1_860 d t :=
  ec82752_1634_1_219 ec82752_1634_1_860

theorem ec82752_1634_1_952 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_1634_1_147 ec82752_1634_1_860 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec82752_1634_1_147 ec82752_1634_1_860) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_147 d) :=
  ec82752_1634_1_235 ec82752_1634_1_860

theorem ec82752_1634_1_957 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_1634_1_147 ec82752_1634_1_860 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec82752_1634_1_147 ec82752_1634_1_860) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_147 d) :=
  ec82752_1634_1_238 ec82752_1634_1_860

theorem ec82752_1634_1_995 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 ec82752_1634_1_910 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 ec82752_1634_1_910 d t :=
  ec82752_1634_1_232 ec82752_1634_1_910

theorem ec82752_1634_1_998 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 ec82752_1634_1_910 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_1634_1_148 ec82752_1634_1_910) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_148 d) :=
  ec82752_1634_1_209 ec82752_1634_1_910

theorem ec82752_1634_1_1005 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 ec82752_1634_1_910 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_1634_1_148 ec82752_1634_1_910) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_148 d) :=
  ec82752_1634_1_211 ec82752_1634_1_910

@[reducible] noncomputable def ec82752_1634_1_1033 :
    Nat :=
  Nat.add ec82752_1634_1_710 ec82752_1634_1_609

theorem ec82752_1634_1_1049 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_912 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec82752_1634_1_124) ec82752_1634_1_307 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_912 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec82752_1634_1_124)) (Nat.mul n ec82752_1634_1_307) :=
  ec82752_1634_1_932 ec82752_1634_1_124 ec82752_1634_1_307

@[reducible] noncomputable def ec82752_1634_1_1050 :
    Nat :=
  Nat.add ec82752_1634_1_771 ec82752_1634_1_599

@[reducible] noncomputable def ec82752_1634_1_1056 :
    Nat :=
  ec82752_1634_1_34 ec82752_1634_1_1050

@[reducible] noncomputable def ec82752_1634_1_1061 :
    Nat :=
  Nat.add ec82752_1634_1_640 ec82752_1634_1_798

@[reducible] noncomputable def ec82752_1634_1_1065 :
    Nat :=
  ec82752_1634_1_34 ec82752_1634_1_1061

@[reducible] noncomputable def ec82752_1634_1_1085 :
    Nat :=
  Nat.add ec82752_1634_1_612 ec82752_1634_1_903

@[reducible] noncomputable def ec82752_1634_1_1090 :
    Nat :=
  Nat.add ec82752_1634_1_829 ec82752_1634_1_767

@[reducible] noncomputable def ec82752_1634_1_1093 :
    Nat :=
  ec82752_1634_1_34 ec82752_1634_1_1085

@[reducible] noncomputable def ec82752_1634_1_1096 :
    Nat :=
  Nat.add ec82752_1634_1_760 ec82752_1634_1_853

@[reducible] noncomputable def ec82752_1634_1_1098 :
    Nat :=
  Nat.add ec82752_1634_1_689 ec82752_1634_1_896

@[reducible] noncomputable def ec82752_1634_1_1101 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec82752_1634_1_1090

@[reducible] noncomputable def ec82752_1634_1_1114 :
    Nat :=
  ec82752_1634_1_34 ec82752_1634_1_1096

@[reducible] noncomputable def ec82752_1634_1_1115 :
    Nat :=
  Nat.add ec82752_1634_1_846 ec82752_1634_1_842

theorem ec82752_1634_1_1124 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_1634_1_204 (ec82752_1634_1_1075 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec82752_1634_1_204 (ec82752_1634_1_1075 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_204 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_299 (ec82752_1634_1_1075 P)

theorem ec82752_1634_1_1129 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_1634_1_204 (ec82752_1634_1_1075 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_1634_1_204 (ec82752_1634_1_1075 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_262 (ec82752_1634_1_1075 P)

theorem ec82752_1634_1_1132 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_1634_1_204 (ec82752_1634_1_1075 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec82752_1634_1_204 (ec82752_1634_1_1075 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_204 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_280 (ec82752_1634_1_1075 P)

@[reducible] noncomputable def ec82752_1634_1_1136 :
    Nat :=
  Nat.add ec82752_1634_1_839 ec82752_1634_1_877

@[reducible] noncomputable def ec82752_1634_1_1149 :
    Nat :=
  ec82752_1634_1_34 ec82752_1634_1_1115

@[reducible] noncomputable def ec82752_1634_1_1157 :
    Nat :=
  ec82752_1634_1_34 ec82752_1634_1_1136

@[reducible] noncomputable def ec82752_1634_1_1171 :
    Nat :=
  Nat.add ec82752_1634_1_908 ec82752_1634_1_869

theorem ec82752_1634_1_1182 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_1634_1_130 ec82752_1634_1_602 ec82752_1634_1_87 ec82752_1634_1_450 :=
  ec82752_1634_1_745 ec82752_1634_1_87 ec82752_1634_1_72 ec82752_1634_1_450 ec82752_1634_1_741

@[reducible] noncomputable def ec82752_1634_1_1187 :
    Nat :=
  Nat.add ec82752_1634_1_779 ec82752_1634_1_1033

theorem ec82752_1634_1_1206 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_669 P) ec82752_1634_1_79 (ec82752_1634_1_467 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_820 P ec82752_1634_1_79 (ec82752_1634_1_131 P) (ec82752_1634_1_467 P) (ec82752_1634_1_813 P)

theorem ec82752_1634_1_1233 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_1634_1_233 ec82752_1634_1_808 ec82752_1634_1_157 ec82752_1634_1_603 :=
  ec82752_1634_1_927 ec82752_1634_1_157 ec82752_1634_1_77 ec82752_1634_1_603 ec82752_1634_1_925

@[reducible] noncomputable def ec82752_1634_1_1238 :
    Nat :=
  Nat.add ec82752_1634_1_1171 ec82752_1634_1_888

@[reducible] noncomputable def ec82752_1634_1_1244 :
    Nat :=
  ec82752_1634_1_34 ec82752_1634_1_1238

theorem ec82752_1634_1_1248 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_1634_1_147 ec82752_1634_1_860 ec82752_1634_1_101 ec82752_1634_1_699 :=
  ec82752_1634_1_946 ec82752_1634_1_101 ec82752_1634_1_72 ec82752_1634_1_699 ec82752_1634_1_939

theorem ec82752_1634_1_1254 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_1634_1_130 ec82752_1634_1_602 ec82752_1634_1_30 ec82752_1634_1_294 :=
  ec82752_1634_1_745 ec82752_1634_1_30 ec82752_1634_1_77 ec82752_1634_1_294 ec82752_1634_1_1182

theorem ec82752_1634_1_1261 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 ec82752_1634_1_910 ec82752_1634_1_79 ec82752_1634_1_451 :=
  ec82752_1634_1_995 ec82752_1634_1_79 ec82752_1634_1_524 ec82752_1634_1_451 ec82752_1634_1_1006

@[reducible] noncomputable def ec82752_1634_1_1263 :
    Nat :=
  Nat.add ec82752_1634_1_1114 ec82752_1634_1_1093

theorem ec82752_1634_1_1266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 (ec82752_1634_1_669 P) ec82752_1634_1_46 ec82752_1634_1_290 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_820 P ec82752_1634_1_46 (ec82752_1634_1_99 P) ec82752_1634_1_290 (ec82752_1634_1_1206 P)

@[reducible] noncomputable def ec82752_1634_1_1271 :
    Nat :=
  Nat.add ec82752_1634_1_1101 ec82752_1634_1_1149

@[reducible] noncomputable def ec82752_1634_1_1290 :
    Nat :=
  Nat.add ec82752_1634_1_1157 ec82752_1634_1_1187

theorem ec82752_1634_1_1301 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_1634_1_233 ec82752_1634_1_808 ec82752_1634_1_84 ec82752_1634_1_453 :=
  ec82752_1634_1_927 ec82752_1634_1_84 ec82752_1634_1_69 ec82752_1634_1_453 ec82752_1634_1_1233

@[reducible] noncomputable def ec82752_1634_1_1302 :
    Nat :=
  Nat.add ec82752_1634_1_1065 ec82752_1634_1_1244

theorem ec82752_1634_1_1310 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec82752_1634_1_147 ec82752_1634_1_860 ec82752_1634_1_23 ec82752_1634_1_309 :=
  ec82752_1634_1_946 ec82752_1634_1_23 ec82752_1634_1_456 ec82752_1634_1_309 ec82752_1634_1_1248

theorem ec82752_1634_1_1313 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_1634_1_148 ec82752_1634_1_910 ec82752_1634_1_46 ec82752_1634_1_290 :=
  ec82752_1634_1_995 ec82752_1634_1_46 ec82752_1634_1_66 ec82752_1634_1_290 ec82752_1634_1_1261

theorem ec82752_1634_1_1316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_1634_1_204 (ec82752_1634_1_1075 P) ec82752_1634_1_155 (ec82752_1634_1_907 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1129 P ec82752_1634_1_155 ec82752_1634_1_456 (ec82752_1634_1_907 P) (ec82752_1634_1_1126 P)

@[reducible] noncomputable def ec82752_1634_1_1325 :
    Nat :=
  Nat.add ec82752_1634_1_1056 ec82752_1634_1_1290

theorem ec82752_1634_1_1333 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec82752_1634_1_233 ec82752_1634_1_808 ec82752_1634_1_25 ec82752_1634_1_268 :=
  ec82752_1634_1_927 ec82752_1634_1_25 ec82752_1634_1_66 ec82752_1634_1_268 ec82752_1634_1_1301

@[reducible] noncomputable def ec82752_1634_1_1357 :
    Nat :=
  Nat.add ec82752_1634_1_1271 ec82752_1634_1_1263

theorem ec82752_1634_1_1358 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec82752_1634_1_233 ec82752_1634_1_808) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec82752_1634_1_124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_233 (nat_lit 1)) :=
  ec82752_1634_1_919 (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec82752_1634_1_1333

theorem ec82752_1634_1_1392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_1634_1_204 (ec82752_1634_1_1075 P) ec82752_1634_1_110 ec82752_1634_1_494 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1129 P ec82752_1634_1_110 (ec82752_1634_1_471 P) ec82752_1634_1_494 (ec82752_1634_1_1316 P)

theorem ec82752_1634_1_1434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_1634_1_204 (ec82752_1634_1_1075 P) ec82752_1634_1_37 ec82752_1634_1_313 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1129 P ec82752_1634_1_37 ec82752_1634_1_175 ec82752_1634_1_313 (ec82752_1634_1_1392 P)

theorem ec82752_1634_1_1439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec82752_1634_1_204 (ec82752_1634_1_1075 P)) ec82752_1634_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_204 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1124 P (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec82752_1634_1_1434 P)

theorem ec82752_1634_1_1456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) ec82752_1634_1_124 ec82752_1634_1_656 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec82752_1634_1_124) (Nat.mul n ec82752_1634_1_656) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1450 P C f A j ec82752_1634_1_124 ec82752_1634_1_656

theorem ec82752_1634_1_1457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_1634_1_858 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul n ec82752_1634_1_858) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1450 P C f A j (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_1634_1_858

theorem ec82752_1634_1_1467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec82752_1634_1_350 (ec82752_1634_1_1334 P) ec82752_1634_1_266 (ec82752_1634_1_1284 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1341 P ec82752_1634_1_266 (ec82752_1634_1_1167 P) (ec82752_1634_1_1284 P) (ec82752_1634_1_1344 P)

theorem ec82752_1634_1_1472 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_1634_1_503 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec82752_1634_1_104 ec82752_1634_1_758 (Nat.add ec82752_1634_1_320 ec82752_1634_1_432) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_1634_1_503 (nat_lit 0) (ec82752_1634_1_114 ec82752_1634_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec82752_1634_1_864) (ec82752_1634_1_863 ec82752_1634_1_31 ec82752_1634_1_503 ec82752_1634_1_311 ec82752_1634_1_861) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec82752_1634_1_864 ec82752_1634_1_320 ec82752_1634_1_432 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec82752_1634_1_864 ec82752_1634_1_205 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec82752_1634_1_864 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_1634_1_124 (nat_lit 0) ec82752_1634_1_136 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec82752_1634_1_864) (ec82752_1634_1_862 (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec82752_1634_1_1226) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec82752_1634_1_864 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec82752_1634_1_124) ec82752_1634_1_503 ec82752_1634_1_206 ec82752_1634_1_230 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec82752_1634_1_864 ec82752_1634_1_124 ec82752_1634_1_160 (nat_lit 1000000) (ec82752_1634_1_863 (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec82752_1634_1_1226)) (ec82752_1634_1_862 ec82752_1634_1_31 ec82752_1634_1_503 ec82752_1634_1_311 ec82752_1634_1_861) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec82752_1634_1_503 ec82752_1634_1_124 Bool.false (nat_lit 1000000) (nat_lit 0) ec82752_1634_1_478)))

theorem ec82752_1634_1_1473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec82752_1634_1_89 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_1634_1_503 (ec82752_1634_1_89 P) ec82752_1634_1_1472 (ec82752_1634_1_544 P)

theorem ec82752_1634_1_1474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec82752_1634_1_89 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec82752_1634_1_39 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec82752_1634_1_89 P) (ec82752_1634_1_39 P) (ec82752_1634_1_20 P) (ec82752_1634_1_1473 P)

theorem ec82752_1634_1_1476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_1634_1_621 (ec82752_1634_1_471 P) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec82752_1634_1_447 P) ec82752_1634_1_165 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec82752_1634_1_447 P) ec82752_1634_1_165) (ec82752_1634_1_471 P) ec82752_1634_1_621 (ec82752_1634_1_106 (nat_lit 64) (ec82752_1634_1_447 P) ec82752_1634_1_124 ((ec82752_1634_1_365 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec82752_1634_1_89 P) (ec82752_1634_1_39 P) (ec82752_1634_1_1473 P) (ec82752_1634_1_20 P))))

theorem ec82752_1634_1_1477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec82752_1634_1_350 (ec82752_1634_1_1334 P)) (ec82752_1634_1_590 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_350 ec82752_1634_1_196) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1343 P ec82752_1634_1_196 (ec82752_1634_1_590 P) (ec82752_1634_1_1252 P) (ec82752_1634_1_1467 P)

theorem ec82752_1634_1_1478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec82752_1634_1_350 (ec82752_1634_1_1334 P) ec82752_1634_1_196 (ec82752_1634_1_1252 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1341 P ec82752_1634_1_196 (ec82752_1634_1_590 P) (ec82752_1634_1_1252 P) (ec82752_1634_1_1467 P)

theorem ec82752_1634_1_1482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec82752_1634_1_350 (ec82752_1634_1_1334 P)) (ec82752_1634_1_764 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_350 ec82752_1634_1_139) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1343 P ec82752_1634_1_139 (ec82752_1634_1_764 P) (ec82752_1634_1_1194 P) (ec82752_1634_1_1478 P)

theorem ec82752_1634_1_1483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec82752_1634_1_350 (ec82752_1634_1_1334 P) ec82752_1634_1_139 (ec82752_1634_1_1194 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1341 P ec82752_1634_1_139 (ec82752_1634_1_764 P) (ec82752_1634_1_1194 P) (ec82752_1634_1_1478 P)

theorem ec82752_1634_1_1484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1015 P) (Nat.mul (Nat.succ (nat_lit 255)) ec82752_1634_1_511) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec82752_1634_1_1015 P) ec82752_1634_1_511 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec82752_1634_1_1015 P) ec82752_1634_1_524 (ec82752_1634_1_131 P) ec82752_1634_1_284 ec82752_1634_1_354 (ec82752_1634_1_1014 P ec82752_1634_1_46 ec82752_1634_1_524 ec82752_1634_1_290 (ec82752_1634_1_1272 P)) (ec82752_1634_1_1017 P ec82752_1634_1_79 (ec82752_1634_1_131 P) ec82752_1634_1_780 (ec82752_1634_1_1021 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec82752_1634_1_503 (ec82752_1634_1_89 P) (ec82752_1634_1_544 P) ec82752_1634_1_1472))

theorem ec82752_1634_1_1489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec82752_1634_1_350 (ec82752_1634_1_1334 P) ec82752_1634_1_85 (ec82752_1634_1_1031 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1341 P ec82752_1634_1_85 (ec82752_1634_1_759 P) (ec82752_1634_1_1031 P) (ec82752_1634_1_1483 P)

theorem ec82752_1634_1_1494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec82752_1634_1_350 (ec82752_1634_1_1334 P) ec82752_1634_1_1 (ec82752_1634_1_248 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1341 P ec82752_1634_1_1 (ec82752_1634_1_898 P) (ec82752_1634_1_248 P) (ec82752_1634_1_1489 P)

theorem ec82752_1634_1_1540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_598 ec82752_1634_1_390) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1442 P C f A j ec82752_1634_1_390 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec82752_1634_1_1298 P) (ec82752_1634_1_1536 P C f A j)

theorem ec82752_1634_1_1541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j) ec82752_1634_1_390 (ec82752_1634_1_1298 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1444 P C f A j ec82752_1634_1_390 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec82752_1634_1_1298 P) (ec82752_1634_1_1536 P C f A j)

theorem ec82752_1634_1_1544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_571 ec82752_1634_1_750) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1542 P (ec82752_1634_1_635 P)

theorem ec82752_1634_1_1545 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_912 (Nat.add ec82752_1634_1_661 ec82752_1634_1_1098) (Bool.or Bool.true Bool.true) :=
  ec82752_1634_1_934 ec82752_1634_1_661 ec82752_1634_1_1098 Bool.true Bool.true (ec82752_1634_1_935 ec82752_1634_1_618 Bool.true (nat_lit 38399) (ec82752_1634_1_937 ec82752_1634_1_186 ec82752_1634_1_128 ec82752_1634_1_341 ec82752_1634_1_410 (ec82752_1634_1_1049 (nat_lit 69) ec82752_1634_1_1358) (ec82752_1634_1_930 ec82752_1634_1_69 ec82752_1634_1_383 (nat_lit 100) (ec82752_1634_1_922 ec82752_1634_1_84 ec82752_1634_1_69 ec82752_1634_1_453 ec82752_1634_1_1233)) ec82752_1634_1_1488)) (ec82752_1634_1_934 ec82752_1634_1_689 ec82752_1634_1_896 Bool.true Bool.false (ec82752_1634_1_935 ec82752_1634_1_641 Bool.true (nat_lit 99) (ec82752_1634_1_937 ec82752_1634_1_176 ec82752_1634_1_116 ec82752_1634_1_329 ec82752_1634_1_440 (ec82752_1634_1_1049 (nat_lit 61479) ec82752_1634_1_1358) (ec82752_1634_1_930 ec82752_1634_1_77 ec82752_1634_1_408 (nat_lit 6400) (ec82752_1634_1_922 ec82752_1634_1_157 ec82752_1634_1_77 ec82752_1634_1_603 ec82752_1634_1_925)) (ec82752_1634_1_237 ec82752_1634_1_602 (Nat.add ec82752_1634_1_584 ec82752_1634_1_585) ec82752_1634_1_176 ec82752_1634_1_116 (Nat.mul (nat_lit 61479) ec82752_1634_1_217) (Nat.mul (nat_lit 6400) ec82752_1634_1_272) (ec82752_1634_1_751 ec82752_1634_1_124 ec82752_1634_1_217 (nat_lit 61479) (ec82752_1634_1_739 (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec82752_1634_1_1254)) (ec82752_1634_1_756 ec82752_1634_1_77 ec82752_1634_1_272 (nat_lit 6400) (ec82752_1634_1_743 ec82752_1634_1_30 ec82752_1634_1_77 ec82752_1634_1_294 ec82752_1634_1_1182)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec82752_1634_1_744 ec82752_1634_1_584 ec82752_1634_1_585 Bool.true Bool.false (ec82752_1634_1_757 ec82752_1634_1_523 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec82752_1634_1_744 ec82752_1634_1_179 ec82752_1634_1_115 ec82752_1634_1_301 ec82752_1634_1_381 (ec82752_1634_1_756 ec82752_1634_1_124 ec82752_1634_1_229 (nat_lit 20493) (ec82752_1634_1_743 (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec82752_1634_1_1254)) (ec82752_1634_1_751 ec82752_1634_1_72 ec82752_1634_1_338 (nat_lit 12800) (ec82752_1634_1_739 ec82752_1634_1_87 ec82752_1634_1_72 ec82752_1634_1_450 ec82752_1634_1_741)) (ec82752_1634_1_228 ec82752_1634_1_860 (Nat.add ec82752_1634_1_546 ec82752_1634_1_629) ec82752_1634_1_179 ec82752_1634_1_115 ec82752_1634_1_270 (Nat.mul (nat_lit 12800) ec82752_1634_1_355) (ec82752_1634_1_969 ec82752_1634_1_124 ec82752_1634_1_207 (nat_lit 20493) (ec82752_1634_1_952 (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec82752_1634_1_1310)) (ec82752_1634_1_964 ec82752_1634_1_72 ec82752_1634_1_355 (nat_lit 12800) (ec82752_1634_1_957 ec82752_1634_1_101 ec82752_1634_1_72 ec82752_1634_1_699 ec82752_1634_1_939)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec82752_1634_1_955 ec82752_1634_1_546 ec82752_1634_1_629 Bool.true Bool.false (ec82752_1634_1_962 ec82752_1634_1_517 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec82752_1634_1_955 ec82752_1634_1_186 ec82752_1634_1_477 ec82752_1634_1_304 ec82752_1634_1_344 (ec82752_1634_1_964 ec82752_1634_1_124 ec82752_1634_1_197 (nat_lit 69) (ec82752_1634_1_957 (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec82752_1634_1_1310)) (ec82752_1634_1_969 ec82752_1634_1_456 ec82752_1634_1_298 (nat_lit 100) (ec82752_1634_1_952 ec82752_1634_1_23 ec82752_1634_1_456 ec82752_1634_1_309 ec82752_1634_1_1248)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec82752_1634_1_962 ec82752_1634_1_565 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec82752_1634_1_955 ec82752_1634_1_479 ec82752_1634_1_123 ec82752_1634_1_352 ec82752_1634_1_392 (ec82752_1634_1_964 ec82752_1634_1_456 ec82752_1634_1_278 (nat_lit 594) (ec82752_1634_1_957 ec82752_1634_1_23 ec82752_1634_1_456 ec82752_1634_1_309 ec82752_1634_1_1248)) (ec82752_1634_1_969 ec82752_1634_1_72 ec82752_1634_1_356 (nat_lit 256) (ec82752_1634_1_952 ec82752_1634_1_101 ec82752_1634_1_72 ec82752_1634_1_699 ec82752_1634_1_939)) ec82752_1634_1_326)))))) (ec82752_1634_1_757 ec82752_1634_1_536 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec82752_1634_1_744 ec82752_1634_1_120 ec82752_1634_1_77 ec82752_1634_1_391 ec82752_1634_1_295 (ec82752_1634_1_756 ec82752_1634_1_72 ec82752_1634_1_359 (nat_lit 6) (ec82752_1634_1_743 ec82752_1634_1_87 ec82752_1634_1_72 ec82752_1634_1_450 ec82752_1634_1_741)) (ec82752_1634_1_739 ec82752_1634_1_30 ec82752_1634_1_77 ec82752_1634_1_294 ec82752_1634_1_1182) ec82752_1634_1_191)))))) (ec82752_1634_1_935 ec82752_1634_1_873 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec82752_1634_1_912 ec82752_1634_1_271 ec82752_1634_1_66 ec82752_1634_1_687 ec82752_1634_1_332 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec82752_1634_1_912 ec82752_1634_1_112 ec82752_1634_1_77 ec82752_1634_1_413 ec82752_1634_1_416 (ec82752_1634_1_932 ec82752_1634_1_69 ec82752_1634_1_389 (nat_lit 6) (ec82752_1634_1_919 ec82752_1634_1_84 ec82752_1634_1_69 ec82752_1634_1_453 ec82752_1634_1_1233)) (ec82752_1634_1_919 ec82752_1634_1_157 ec82752_1634_1_77 ec82752_1634_1_603 ec82752_1634_1_925)) (ec82752_1634_1_922 ec82752_1634_1_25 ec82752_1634_1_66 ec82752_1634_1_268 ec82752_1634_1_1301) ec82752_1634_1_319)))

theorem ec82752_1634_1_1546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 3) ec82752_1634_1_858) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1457 P C f A j (nat_lit 3) (ec82752_1634_1_1540 P C f A j)

theorem ec82752_1634_1_1547 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 10000) ec82752_1634_1_844) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1455 P C f A j (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_1634_1_844 (nat_lit 10000) (ec82752_1634_1_1446 P C f A j ec82752_1634_1_390 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec82752_1634_1_1298 P) (ec82752_1634_1_1536 P C f A j))

theorem ec82752_1634_1_1548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 383) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 383) ec82752_1634_1_858) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1457 P C f A j (nat_lit 383) (ec82752_1634_1_1540 P C f A j)

theorem ec82752_1634_1_1549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_1634_1_124 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add (nat_lit 0) ec82752_1634_1_567) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1425 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_1634_1_124 (nat_lit 0) ec82752_1634_1_567 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec82752_1634_1_1420 P)) (ec82752_1634_1_1539 P)

theorem ec82752_1634_1_1550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add (nat_lit 0) ec82752_1634_1_567) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1549 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec82752_1634_1_1555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j)) (ec82752_1634_1_659 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_598 ec82752_1634_1_346) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1442 P C f A j ec82752_1634_1_346 (ec82752_1634_1_659 P) (ec82752_1634_1_1268 P) (ec82752_1634_1_1541 P C f A j)

theorem ec82752_1634_1_1556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec82752_1634_1_659 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_598 ec82752_1634_1_346) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1446 P C f A j ec82752_1634_1_346 (ec82752_1634_1_659 P) (ec82752_1634_1_1268 P) (ec82752_1634_1_1541 P C f A j)

theorem ec82752_1634_1_1557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j) ec82752_1634_1_346 (ec82752_1634_1_1268 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1444 P C f A j ec82752_1634_1_346 (ec82752_1634_1_659 P) (ec82752_1634_1_1268 P) (ec82752_1634_1_1541 P C f A j)

theorem ec82752_1634_1_1563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.mul (Nat.succ (nat_lit 99)) ec82752_1634_1_1039) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1410 P ec82752_1634_1_1039 Bool.false (nat_lit 99) (ec82752_1634_1_1544 P)

theorem ec82752_1634_1_1565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @LE.le.{0} Real Real.instLE (ec82752_1634_1_382 P C f A j) (ec82752_1634_1_600 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_924 ec82752_1634_1_956) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1454 P C f A j (ec82752_1634_1_382 P C f A j) (ec82752_1634_1_600 P) ec82752_1634_1_924 ec82752_1634_1_956 (ec82752_1634_1_1446 P C f A j ec82752_1634_1_476 (ec82752_1634_1_382 P C f A j) (ec82752_1634_1_1370 P) (ec82752_1634_1_1506 P C f A j)) (ec82752_1634_1_1442 P C f A j ec82752_1634_1_515 (ec82752_1634_1_600 P) (ec82752_1634_1_1412 P C f A j) (ec82752_1634_1_1496 P C f A j))

theorem ec82752_1634_1_1567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.mul (Nat.succ (nat_lit 3487146526659951110366267637759)) ec82752_1634_1_594) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1426 P ec82752_1634_1_594 Bool.true (nat_lit 3487146526659951110366267637759) (ec82752_1634_1_1550 P)

theorem ec82752_1634_1_1570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec82752_1634_1_660 P) (ec82752_1634_1_596 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_612 ec82752_1634_1_903) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1429 P (ec82752_1634_1_596 P) (ec82752_1634_1_660 P) ec82752_1634_1_612 ec82752_1634_1_903 (ec82752_1634_1_1419 P ec82752_1634_1_19 (ec82752_1634_1_596 P) ec82752_1634_1_306 (ec82752_1634_1_1535 P)) (ec82752_1634_1_1421 P ec82752_1634_1_516 (ec82752_1634_1_660 P) (ec82752_1634_1_1361 P) (ec82752_1634_1_1417 P))

theorem ec82752_1634_1_1572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_612 ec82752_1634_1_903) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1570 P (ec82752_1634_1_635 P)

theorem ec82752_1634_1_1574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec82752_1634_1_68 P))) ec82752_1634_1_871 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec82752_1634_1_1443 P C f A j) (ec82752_1634_1_68 P) ec82752_1634_1_871 (ec82752_1634_1_1548 P C f A j)

theorem ec82752_1634_1_1579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (ec82752_1634_1_547 P) ec82752_1634_1_900 → @Eq.{1} Real (ec82752_1634_1_547 P) (ec82752_1634_1_61 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_878 ec82752_1634_1_900) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1449 P C f A j (ec82752_1634_1_61 P) (ec82752_1634_1_547 P) ec82752_1634_1_878 ec82752_1634_1_900 (ec82752_1634_1_1547 P C f A j)

theorem ec82752_1634_1_1580 :
    @LT.lt.{0} Real Real.instLT ec82752_1634_1_168 ec82752_1634_1_127 :=
  ec82752_1634_1_259 ec82752_1634_1_808 (Nat.add ec82752_1634_1_661 ec82752_1634_1_1098) ec82752_1634_1_168 ec82752_1634_1_127 (Nat.mul (nat_lit 3519) ec82752_1634_1_269) (Nat.mul (nat_lit 256) ec82752_1634_1_361) (ec82752_1634_1_930 ec82752_1634_1_124 ec82752_1634_1_269 (nat_lit 3519) (ec82752_1634_1_922 (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec82752_1634_1_1333)) (ec82752_1634_1_932 ec82752_1634_1_66 ec82752_1634_1_361 (nat_lit 256) (ec82752_1634_1_919 ec82752_1634_1_25 ec82752_1634_1_66 ec82752_1634_1_268 ec82752_1634_1_1301)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) ec82752_1634_1_1545

theorem ec82752_1634_1_1582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec82752_1634_1_70 P)) ec82752_1634_1_732 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_1634_1_659 P) (ec82752_1634_1_70 P))) (Nat.add ec82752_1634_1_835 ec82752_1634_1_732) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec82752_1634_1_1443 P C f A j) (ec82752_1634_1_659 P) (ec82752_1634_1_70 P) ec82752_1634_1_835 ec82752_1634_1_732 (ec82752_1634_1_1556 P C f A j)

theorem ec82752_1634_1_1583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j) ec82752_1634_1_302 (ec82752_1634_1_1235 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1444 P C f A j ec82752_1634_1_302 (ec82752_1634_1_447 P) (ec82752_1634_1_1235 P) (ec82752_1634_1_1557 P C f A j)

theorem ec82752_1634_1_1584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j)) (ec82752_1634_1_447 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_598 ec82752_1634_1_302) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1442 P C f A j ec82752_1634_1_302 (ec82752_1634_1_447 P) (ec82752_1634_1_1235 P) (ec82752_1634_1_1557 P C f A j)

theorem ec82752_1634_1_1585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec82752_1634_1_447 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_598 ec82752_1634_1_302) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1446 P C f A j ec82752_1634_1_302 (ec82752_1634_1_447 P) (ec82752_1634_1_1235 P) (ec82752_1634_1_1557 P C f A j)

theorem ec82752_1634_1_1590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec82752_1634_1_1085) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1426 P ec82752_1634_1_1085 Bool.false (nat_lit 19660799) (ec82752_1634_1_1572 P)

theorem ec82752_1634_1_1591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec82752_1634_1_547 P) (ec82752_1634_1_61 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_760 ec82752_1634_1_853) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1429 P (ec82752_1634_1_61 P) (ec82752_1634_1_547 P) ec82752_1634_1_760 ec82752_1634_1_853 (ec82752_1634_1_1424 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_1634_1_724 (nat_lit 10000) (ec82752_1634_1_1419 P ec82752_1634_1_315 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec82752_1634_1_1207 P) (ec82752_1634_1_1518 P))) (ec82752_1634_1_1421 P ec82752_1634_1_433 (ec82752_1634_1_547 P) (ec82752_1634_1_1306 P) (ec82752_1634_1_1495 P))

theorem ec82752_1634_1_1593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_760 ec82752_1634_1_853) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1591 P (ec82752_1634_1_986 P)

theorem ec82752_1634_1_1595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (ec82752_1634_1_611 P) ec82752_1634_1_879 → @Eq.{1} Real (ec82752_1634_1_611 P) (ec82752_1634_1_108 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_871 ec82752_1634_1_879) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1449 P C f A j (ec82752_1634_1_108 P) (ec82752_1634_1_611 P) ec82752_1634_1_871 ec82752_1634_1_879 (ec82752_1634_1_1574 P C f A j)

theorem ec82752_1634_1_1602 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_999 (Nat.add ec82752_1634_1_256 ec82752_1634_1_351) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec82752_1634_1_999 ec82752_1634_1_168 ec82752_1634_1_127 ec82752_1634_1_256 ec82752_1634_1_351 (ec82752_1634_1_1007 ec82752_1634_1_124 ec82752_1634_1_242 (nat_lit 3519) (ec82752_1634_1_1005 (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec82752_1634_1_1313)) (ec82752_1634_1_1010 ec82752_1634_1_66 ec82752_1634_1_305 (nat_lit 256) (ec82752_1634_1_998 ec82752_1634_1_46 ec82752_1634_1_66 ec82752_1634_1_290 ec82752_1634_1_1261)) ec82752_1634_1_1580

theorem ec82752_1634_1_1603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_1634_1_858 → @LE.le.{0} Real Real.instLE (ec82752_1634_1_447 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_784 ec82752_1634_1_858) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1454 P C f A j (ec82752_1634_1_447 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_1634_1_784 ec82752_1634_1_858 (ec82752_1634_1_1585 P C f A j)

theorem ec82752_1634_1_1604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec82752_1634_1_788 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_598 ec82752_1634_1_245) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1446 P C f A j ec82752_1634_1_245 (ec82752_1634_1_788 P) (ec82752_1634_1_1158 P) (ec82752_1634_1_1583 P C f A j)

theorem ec82752_1634_1_1605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j) ec82752_1634_1_245 (ec82752_1634_1_1158 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1444 P C f A j ec82752_1634_1_245 (ec82752_1634_1_788 P) (ec82752_1634_1_1158 P) (ec82752_1634_1_1583 P C f A j)

theorem ec82752_1634_1_1606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j)) (ec82752_1634_1_788 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_598 ec82752_1634_1_245) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1442 P C f A j ec82752_1634_1_245 (ec82752_1634_1_788 P) (ec82752_1634_1_1158 P) (ec82752_1634_1_1583 P C f A j)

theorem ec82752_1634_1_1607 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_999 ec82752_1634_1_545 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_999 (Nat.add ec82752_1634_1_520 ec82752_1634_1_545) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec82752_1634_1_999 ec82752_1634_1_520 ec82752_1634_1_545 Bool.true Bool.false ec82752_1634_1_1602

theorem ec82752_1634_1_1608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec82752_1634_1_1096) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1426 P ec82752_1634_1_1096 Bool.false (nat_lit 19660799) (ec82752_1634_1_1593 P)

theorem ec82752_1634_1_1610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_924 ec82752_1634_1_956) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1565 P C f A j (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false (ec82752_1634_1_348 P C f A j) (ec82752_1634_1_576 P) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.small P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules Bool.false (ec82752_1634_1_236 P C f A j)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec82752_1634_1_552 P) (ec82752_1634_1_600 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec82752_1634_1_88 (ec82752_1634_1_737 P) (Nat.add ec82752_1634_1_325 ec82752_1634_1_430) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec82752_1634_1_552 P) (nat_lit 0) (ec82752_1634_1_126 ec82752_1634_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec82752_1634_1_845 P)) (ec82752_1634_1_855 P ec82752_1634_1_36 (ec82752_1634_1_552 P) (ec82752_1634_1_163 P) (ec82752_1634_1_857 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec82752_1634_1_845 P) ec82752_1634_1_325 ec82752_1634_1_430 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec82752_1634_1_845 P) ec82752_1634_1_227 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec82752_1634_1_845 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (nat_lit 0) ec82752_1634_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec82752_1634_1_845 P)) (ec82752_1634_1_852 P (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec82752_1634_1_1223 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec82752_1634_1_447 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec82752_1634_1_316 P) (ec82752_1634_1_60 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec82752_1634_1_845 P) (ec82752_1634_1_71 P) (ec82752_1634_1_552 P) ec82752_1634_1_223 ec82752_1634_1_224 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec82752_1634_1_845 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_1634_1_153 (nat_lit 3) (ec82752_1634_1_855 P (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec82752_1634_1_1223 P))) (ec82752_1634_1_852 P ec82752_1634_1_36 (ec82752_1634_1_552 P) (ec82752_1634_1_163 P) (ec82752_1634_1_857 P)) (ec82752_1634_1_992 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec82752_1634_1_600 P) (ec82752_1634_1_552 P) (ec82752_1634_1_579 P))))

theorem ec82752_1634_1_1611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec82752_1634_1_471 P) (ec82752_1634_1_132 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_829 ec82752_1634_1_767) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1429 P (ec82752_1634_1_132 P) (ec82752_1634_1_471 P) ec82752_1634_1_829 ec82752_1634_1_767 (ec82752_1634_1_1424 P (ec82752_1634_1_99 P) ec82752_1634_1_800 (nat_lit 300) (ec82752_1634_1_1419 P ec82752_1634_1_386 (ec82752_1634_1_99 P) (ec82752_1634_1_1258 P) (ec82752_1634_1_1508 P))) (ec82752_1634_1_1421 P ec82752_1634_1_363 (ec82752_1634_1_471 P) (ec82752_1634_1_1227 P) (ec82752_1634_1_1512 P))

theorem ec82752_1634_1_1612 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_829 ec82752_1634_1_767) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1611 P (ec82752_1634_1_373 P)

theorem ec82752_1634_1_1616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_1099 ec82752_1634_1_1128) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1403 P ec82752_1634_1_1099 ec82752_1634_1_1128 Bool.false Bool.false (ec82752_1634_1_1410 P ec82752_1634_1_1091 Bool.false (nat_lit 99) (ec82752_1634_1_1408 P (ec82752_1634_1_596 P) (ec82752_1634_1_107 P) ec82752_1634_1_761 ec82752_1634_1_833 (ec82752_1634_1_1397 P ec82752_1634_1_419 (ec82752_1634_1_596 P) (ec82752_1634_1_1324 P) (ec82752_1634_1_1486 P)) (ec82752_1634_1_1405 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_1634_1_790 (nat_lit 385) (ec82752_1634_1_1397 P ec82752_1634_1_434 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec82752_1634_1_1350 P) (ec82752_1634_1_1471 P))) (ec82752_1634_1_1100 P))) (ec82752_1634_1_1410 P ec82752_1634_1_1111 Bool.false (nat_lit 99) (ec82752_1634_1_1411 P (ec82752_1634_1_108 P) (ec82752_1634_1_611 P) ec82752_1634_1_827 ec82752_1634_1_843 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec82752_1634_1_1401 P) (ec82752_1634_1_68 P) ec82752_1634_1_827 (ec82752_1634_1_1409 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_1634_1_787 (nat_lit 383) (ec82752_1634_1_1485 P))) (ec82752_1634_1_1399 P ec82752_1634_1_458 (ec82752_1634_1_611 P) (ec82752_1634_1_1356 P) (ec82752_1634_1_1400 P)) (ec82752_1634_1_1102 P)))

theorem ec82752_1634_1_1618 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) ec82752_1634_1_1093 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_1114 ec82752_1634_1_1093) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1428 P ec82752_1634_1_1114 ec82752_1634_1_1093 Bool.false Bool.false (ec82752_1634_1_1608 P)

theorem ec82752_1634_1_1619 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec82752_1634_1_788 P))) (Nat.mul (nat_lit 65536) ec82752_1634_1_762) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1455 P C f A j (ec82752_1634_1_788 P) ec82752_1634_1_762 (nat_lit 65536) (ec82752_1634_1_1604 P C f A j)

theorem ec82752_1634_1_1620 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_999 (Nat.add ec82752_1634_1_520 ec82752_1634_1_545) (Bool.or Bool.true Bool.false) :=
  ec82752_1634_1_1607 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec82752_1634_1_999 ec82752_1634_1_511 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec82752_1634_1_999 ec82752_1634_1_66 ec82752_1634_1_524 ec82752_1634_1_284 ec82752_1634_1_354 (ec82752_1634_1_1005 ec82752_1634_1_46 ec82752_1634_1_66 ec82752_1634_1_290 ec82752_1634_1_1261) (ec82752_1634_1_998 ec82752_1634_1_79 ec82752_1634_1_524 ec82752_1634_1_451 ec82752_1634_1_1006) ec82752_1634_1_905))

theorem ec82752_1634_1_1621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j) ec82752_1634_1_142 (ec82752_1634_1_1086 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1444 P C f A j ec82752_1634_1_142 (ec82752_1634_1_70 P) (ec82752_1634_1_1086 P) (ec82752_1634_1_1605 P C f A j)

theorem ec82752_1634_1_1622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec82752_1634_1_70 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_598 ec82752_1634_1_142) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1446 P C f A j ec82752_1634_1_142 (ec82752_1634_1_70 P) (ec82752_1634_1_1086 P) (ec82752_1634_1_1605 P C f A j)

theorem ec82752_1634_1_1623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j)) (ec82752_1634_1_70 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_598 ec82752_1634_1_142) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1442 P C f A j ec82752_1634_1_142 (ec82752_1634_1_70 P) (ec82752_1634_1_1086 P) (ec82752_1634_1_1605 P C f A j)

theorem ec82752_1634_1_1624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec82752_1634_1_1090) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1426 P ec82752_1634_1_1090 Bool.false (nat_lit 65535) (ec82752_1634_1_1612 P)

theorem ec82752_1634_1_1625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.mul (Nat.succ (nat_lit 99)) ec82752_1634_1_1188) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1447 P C f A j ec82752_1634_1_1188 Bool.false (nat_lit 99) (ec82752_1634_1_1610 P C f A j)

theorem ec82752_1634_1_1626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) ec82752_1634_1_1149 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_1101 ec82752_1634_1_1149) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1428 P ec82752_1634_1_1101 ec82752_1634_1_1149 Bool.false Bool.false (ec82752_1634_1_1624 P)

theorem ec82752_1634_1_1627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j) ec82752_1634_1_81 (ec82752_1634_1_941 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1444 P C f A j ec82752_1634_1_81 ec82752_1634_1_456 (ec82752_1634_1_941 P) (ec82752_1634_1_1621 P C f A j)

theorem ec82752_1634_1_1628 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j)) ec82752_1634_1_456 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_598 ec82752_1634_1_81) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1442 P C f A j ec82752_1634_1_81 ec82752_1634_1_456 (ec82752_1634_1_941 P) (ec82752_1634_1_1621 P C f A j)

theorem ec82752_1634_1_1630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec82752_1634_1_456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_598 ec82752_1634_1_81) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1446 P C f A j ec82752_1634_1_81 ec82752_1634_1_456 (ec82752_1634_1_941 P) (ec82752_1634_1_1621 P C f A j)

theorem ec82752_1634_1_1633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (ec82752_1634_1_882 P) ec82752_1634_1_1043 → @LT.lt.{0} Real Real.instLT (ec82752_1634_1_838 P) (ec82752_1634_1_882 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_783 ec82752_1634_1_1043) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1453 P C f A j (ec82752_1634_1_838 P) (ec82752_1634_1_882 P) ec82752_1634_1_783 ec82752_1634_1_1043 (ec82752_1634_1_1619 P C f A j)

theorem ec82752_1634_1_1634 :
    @LT.lt.{0} Real Real.instLT ec82752_1634_1_168 ec82752_1634_1_566 :=
  ec82752_1634_1_244 ec82752_1634_1_910 ec82752_1634_1_911 ec82752_1634_1_168 ec82752_1634_1_566 ec82752_1634_1_277 ec82752_1634_1_377 (ec82752_1634_1_1010 ec82752_1634_1_124 ec82752_1634_1_234 (nat_lit 3519) (ec82752_1634_1_998 (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec82752_1634_1_1313)) (ec82752_1634_1_1007 ec82752_1634_1_524 ec82752_1634_1_360 (nat_lit 256) (ec82752_1634_1_1005 ec82752_1634_1_79 ec82752_1634_1_524 ec82752_1634_1_451 ec82752_1634_1_1006)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec82752_1634_1_1620

theorem ec82752_1634_1_1635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) ec82752_1634_1_717 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1193 ec82752_1634_1_717) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1448 P C f A j ec82752_1634_1_1193 ec82752_1634_1_717 Bool.false Bool.true (ec82752_1634_1_1625 P C f A j)

theorem ec82752_1634_1_1636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec82752_1634_1_131 P) (ec82752_1634_1_99 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_640 ec82752_1634_1_798) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1423 P (ec82752_1634_1_131 P) (ec82752_1634_1_99 P) ec82752_1634_1_640 ec82752_1634_1_798 (ec82752_1634_1_1419 P ec82752_1634_1_96 (ec82752_1634_1_131 P) (ec82752_1634_1_856 P) (ec82752_1634_1_1534 P)) (ec82752_1634_1_1421 P ec82752_1634_1_386 (ec82752_1634_1_99 P) (ec82752_1634_1_1258 P) (ec82752_1634_1_1508 P))

theorem ec82752_1634_1_1637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @Eq.{1} Real (ec82752_1634_1_552 P) (ec82752_1634_1_71 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_979 ec82752_1634_1_876) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1451 P C f A j (ec82752_1634_1_552 P) (ec82752_1634_1_71 P) ec82752_1634_1_979 ec82752_1634_1_876 (ec82752_1634_1_1446 P C f A j ec82752_1634_1_537 (ec82752_1634_1_552 P) (ec82752_1634_1_1431 P C f A j) (ec82752_1634_1_1481 P C f A j)) (ec82752_1634_1_1546 P C f A j)

theorem ec82752_1634_1_1641 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_979 ec82752_1634_1_876) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1637 P C f A j (ec82752_1634_1_992 P)

theorem ec82752_1634_1_1642 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j)) (ec82752_1634_1_759 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_598 ec82752_1634_1_18) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1442 P C f A j ec82752_1634_1_18 (ec82752_1634_1_759 P) ec82752_1634_1_296 (ec82752_1634_1_1627 P C f A j)

theorem ec82752_1634_1_1643 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j) ec82752_1634_1_18 ec82752_1634_1_296 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1444 P C f A j ec82752_1634_1_18 (ec82752_1634_1_759 P) ec82752_1634_1_296 (ec82752_1634_1_1627 P C f A j)

theorem ec82752_1634_1_1644 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec82752_1634_1_759 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_598 ec82752_1634_1_18) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1446 P C f A j ec82752_1634_1_18 (ec82752_1634_1_759 P) ec82752_1634_1_296 (ec82752_1634_1_1627 P C f A j)

theorem ec82752_1634_1_1645 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec82752_1634_1_456)) (Nat.mul (nat_lit 100) ec82752_1634_1_698) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1455 P C f A j ec82752_1634_1_456 ec82752_1634_1_698 (nat_lit 100) (ec82752_1634_1_1630 P C f A j)

theorem ec82752_1634_1_1646 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec82752_1634_1_456) (Nat.mul (nat_lit 1) ec82752_1634_1_713) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1450 P C f A j ec82752_1634_1_456 ec82752_1634_1_713 (nat_lit 1) (ec82752_1634_1_1628 P C f A j)

theorem ec82752_1634_1_1648 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1015 P) (Nat.add ec82752_1634_1_256 ec82752_1634_1_351) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1466 P ec82752_1634_1_1634

theorem ec82752_1634_1_1651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1015 P) ec82752_1634_1_545 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1015 P) (Nat.add ec82752_1634_1_520 ec82752_1634_1_545) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1209 P (ec82752_1634_1_1648 P)

theorem ec82752_1634_1_1652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j)) ec82752_1634_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_598 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1442 P C f A j (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4650495820757462621322661070000)) (ec82752_1634_1_1643 P C f A j)

theorem ec82752_1634_1_1653 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4650495820757462621322661070000) ec82752_1634_1_598 (ec82752_1634_1_1440 P C f A j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec82752_1634_1_124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_598 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1446 P C f A j (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4650495820757462621322661070000)) (ec82752_1634_1_1643 P C f A j)

theorem ec82752_1634_1_1654 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @Eq.{1} Real (ec82752_1634_1_617 P) (ec82752_1634_1_547 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_901 ec82752_1634_1_889) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1449 P C f A j (ec82752_1634_1_547 P) (ec82752_1634_1_617 P) ec82752_1634_1_901 ec82752_1634_1_889 (ec82752_1634_1_1446 P C f A j ec82752_1634_1_469 (ec82752_1634_1_547 P) (ec82752_1634_1_1355 P) (ec82752_1634_1_1515 P C f A j)) (ec82752_1634_1_1442 P C f A j ec82752_1634_1_431 (ec82752_1634_1_617 P) (ec82752_1634_1_1330 P) (ec82752_1634_1_1526 P C f A j))

theorem ec82752_1634_1_1655 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_901 ec82752_1634_1_889) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1654 P C f A j (ec82752_1634_1_581 P)

theorem ec82752_1634_1_1656 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.mul (Nat.succ (nat_lit 99)) ec82752_1634_1_1181) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1447 P C f A j ec82752_1634_1_1181 Bool.false (nat_lit 99) (ec82752_1634_1_1641 P C f A j)

theorem ec82752_1634_1_1657 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) ec82752_1634_1_189 ec82752_1634_1_686 → @LT.lt.{0} Real Real.instLT ec82752_1634_1_477 ec82752_1634_1_189 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_725 ec82752_1634_1_686) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1453 P C f A j ec82752_1634_1_477 ec82752_1634_1_189 ec82752_1634_1_725 ec82752_1634_1_686 (ec82752_1634_1_1645 P C f A j)

theorem ec82752_1634_1_1658 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) ec82752_1634_1_181 ec82752_1634_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_1634_1_759 P) ec82752_1634_1_181) (Nat.add ec82752_1634_1_684 ec82752_1634_1_685) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1452 P C f A j (ec82752_1634_1_759 P) ec82752_1634_1_181 ec82752_1634_1_684 ec82752_1634_1_685 (ec82752_1634_1_1642 P C f A j)

theorem ec82752_1634_1_1661 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (ec82752_1634_1_818 P) ec82752_1634_1_990 → @Eq.{1} Real (ec82752_1634_1_818 P) (ec82752_1634_1_759 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_676 ec82752_1634_1_990) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1449 P C f A j (ec82752_1634_1_759 P) (ec82752_1634_1_818 P) ec82752_1634_1_676 ec82752_1634_1_990 (ec82752_1634_1_1644 P C f A j)

theorem ec82752_1634_1_1665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_640 ec82752_1634_1_798) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1636 P (ec82752_1634_1_1474 P)

theorem ec82752_1634_1_1666 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec82752_1634_1_124) (Nat.mul (nat_lit 70) ec82752_1634_1_656) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1456 P C f A j (nat_lit 70) (ec82752_1634_1_1652 P C f A j)

theorem ec82752_1634_1_1667 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec82752_1634_1_124) (Nat.mul (nat_lit 1048576) ec82752_1634_1_656) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1456 P C f A j (nat_lit 1048576) (ec82752_1634_1_1652 P C f A j)

theorem ec82752_1634_1_1668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec82752_1634_1_124)) (Nat.mul (nat_lit 18446744073709551616) ec82752_1634_1_637) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1455 P C f A j ec82752_1634_1_124 ec82752_1634_1_637 (nat_lit 18446744073709551616) (ec82752_1634_1_1653 P C f A j)

theorem ec82752_1634_1_1670 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.mul (Nat.succ (nat_lit 6553599)) ec82752_1634_1_1173) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1447 P C f A j ec82752_1634_1_1173 Bool.false (nat_lit 6553599) (ec82752_1634_1_1655 P C f A j)

theorem ec82752_1634_1_1672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) ec82752_1634_1_1155 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1185 ec82752_1634_1_1155) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1448 P C f A j ec82752_1634_1_1185 ec82752_1634_1_1155 Bool.false Bool.false (ec82752_1634_1_1656 P C f A j)

theorem ec82752_1634_1_1673 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec82752_1634_1_1061) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1426 P ec82752_1634_1_1061 Bool.false (nat_lit 19660799) (ec82752_1634_1_1665 P)

theorem ec82752_1634_1_1675 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_1634_1_124 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add (nat_lit 0) ec82752_1634_1_656) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1453 P C f A j OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_1634_1_124 (nat_lit 0) ec82752_1634_1_656 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec82752_1634_1_1443 P C f A j)) (ec82752_1634_1_1652 P C f A j)

theorem ec82752_1634_1_1676 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add (nat_lit 0) ec82752_1634_1_656) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1675 P C f A j OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec82752_1634_1_1677 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (ec82752_1634_1_447 P) ec82752_1634_1_792 → @LT.lt.{0} Real Real.instLT ec82752_1634_1_165 (ec82752_1634_1_447 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_671 ec82752_1634_1_792) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1453 P C f A j ec82752_1634_1_165 (ec82752_1634_1_447 P) ec82752_1634_1_671 ec82752_1634_1_792 (ec82752_1634_1_1668 P C f A j)

theorem ec82752_1634_1_1679 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) ec82752_1634_1_1203 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1179 ec82752_1634_1_1203) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1448 P C f A j ec82752_1634_1_1179 ec82752_1634_1_1203 Bool.false Bool.false (ec82752_1634_1_1670 P C f A j)

theorem ec82752_1634_1_1680 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) ec82752_1634_1_1244 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_1065 ec82752_1634_1_1244) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1428 P ec82752_1634_1_1065 ec82752_1634_1_1244 Bool.false Bool.false (ec82752_1634_1_1673 P)

theorem ec82752_1634_1_1684 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1015 P) (Nat.add ec82752_1634_1_520 ec82752_1634_1_545) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1649 P (ec82752_1634_1_1484 P)

theorem ec82752_1634_1_1685 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1015 P) (Nat.add ec82752_1634_1_520 ec82752_1634_1_545) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1651 P (ec82752_1634_1_1484 P)

theorem ec82752_1634_1_1686 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec82752_1634_1_596 P) (ec82752_1634_1_107 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_771 ec82752_1634_1_599) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1429 P (ec82752_1634_1_107 P) (ec82752_1634_1_596 P) ec82752_1634_1_771 ec82752_1634_1_599 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec82752_1634_1_1420 P) (ec82752_1634_1_73 P) ec82752_1634_1_771 (ec82752_1634_1_1422 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_1634_1_721 (nat_lit 385) (ec82752_1634_1_1524 P))) (ec82752_1634_1_1421 P ec82752_1634_1_19 (ec82752_1634_1_596 P) ec82752_1634_1_306 (ec82752_1634_1_1535 P))

theorem ec82752_1634_1_1688 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_771 ec82752_1634_1_599) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1686 P (ec82752_1634_1_1100 P)

theorem ec82752_1634_1_1689 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.mul (Nat.succ (nat_lit 1162623955189365655201959116729)) ec82752_1634_1_665) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1447 P C f A j ec82752_1634_1_665 Bool.true (nat_lit 1162623955189365655201959116729) (ec82752_1634_1_1676 P C f A j)

theorem ec82752_1634_1_1691 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @Eq.{1} Real (ec82752_1634_1_818 P) (ec82752_1634_1_759 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_676 ec82752_1634_1_990) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1661 P C f A j (ec82752_1634_1_1442 P C f A j ec82752_1634_1_574 (ec82752_1634_1_818 P) (ec82752_1634_1_1437 P C f A j) (ec82752_1634_1_1445 P C f A j))

theorem ec82752_1634_1_1692 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_676 ec82752_1634_1_990) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1691 P C f A j (ec82752_1634_1_776 P)

theorem ec82752_1634_1_1694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1420 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_1634_1_447 P) ec82752_1634_1_181) (Nat.add ec82752_1634_1_710 ec82752_1634_1_609) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec82752_1634_1_1420 P) (ec82752_1634_1_447 P) ec82752_1634_1_181 ec82752_1634_1_710 ec82752_1634_1_609 (ec82752_1634_1_1530 P) (ec82752_1634_1_1422 P ec82752_1634_1_124 ec82752_1634_1_567 (nat_lit 1048576) (ec82752_1634_1_1539 P))

theorem ec82752_1634_1_1696 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec82752_1634_1_1050) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1426 P ec82752_1634_1_1050 Bool.false (nat_lit 19660799) (ec82752_1634_1_1688 P)

theorem ec82752_1634_1_1697 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @Eq.{1} Real (ec82752_1634_1_547 P) (ec82752_1634_1_61 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_878 ec82752_1634_1_900) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1579 P C f A j (ec82752_1634_1_1442 P C f A j ec82752_1634_1_469 (ec82752_1634_1_547 P) (ec82752_1634_1_1355 P) (ec82752_1634_1_1515 P C f A j))

theorem ec82752_1634_1_1699 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_878 ec82752_1634_1_900) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1697 P C f A j (ec82752_1634_1_986 P)

theorem ec82752_1634_1_1700 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_1634_1_168 (ec82752_1634_1_210 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1462 P (ec82752_1634_1_1684 P)

theorem ec82752_1634_1_1701 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_1634_1_168 (ec82752_1634_1_210 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1462 P (ec82752_1634_1_1685 P)

theorem ec82752_1634_1_1702 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.mul (Nat.succ (nat_lit 99)) ec82752_1634_1_1152) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1447 P C f A j ec82752_1634_1_1152 Bool.false (nat_lit 99) (ec82752_1634_1_1692 P C f A j)

theorem ec82752_1634_1_1703 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_1087 ec82752_1634_1_1051) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1403 P ec82752_1634_1_1087 ec82752_1634_1_1051 Bool.false Bool.false (ec82752_1634_1_1410 P ec82752_1634_1_1077 Bool.false (nat_lit 199) (ec82752_1634_1_1407 P (ec82752_1634_1_447 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_1634_1_726 ec82752_1634_1_787 (ec82752_1634_1_1397 P ec82752_1634_1_397 (ec82752_1634_1_447 P) (ec82752_1634_1_1308 P) (ec82752_1634_1_1493 P)) (ec82752_1634_1_1485 P) (ec82752_1634_1_60 P))) (ec82752_1634_1_1563 P)

theorem ec82752_1634_1_1706 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_805 P) (Nat.add ec82752_1634_1_256 ec82752_1634_1_385) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec82752_1634_1_805 P) ec82752_1634_1_168 (ec82752_1634_1_210 P) ec82752_1634_1_256 ec82752_1634_1_385 (ec82752_1634_1_832 P ec82752_1634_1_124 ec82752_1634_1_242 (nat_lit 3519) (ec82752_1634_1_802 P (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec82752_1634_1_1266 P))) (ec82752_1634_1_826 P (ec82752_1634_1_131 P) ec82752_1634_1_354 (nat_lit 256) (ec82752_1634_1_817 P ec82752_1634_1_79 (ec82752_1634_1_131 P) (ec82752_1634_1_467 P) (ec82752_1634_1_813 P))) (ec82752_1634_1_1701 P)

theorem ec82752_1634_1_1707 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) ec82752_1634_1_1290 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_1056 ec82752_1634_1_1290) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1428 P ec82752_1634_1_1056 ec82752_1634_1_1290 Bool.false Bool.true (ec82752_1634_1_1696 P)

theorem ec82752_1634_1_1709 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_810 P) (Nat.add ec82752_1634_1_256 ec82752_1634_1_351) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec82752_1634_1_810 P) ec82752_1634_1_168 (ec82752_1634_1_210 P) ec82752_1634_1_256 ec82752_1634_1_351 (ec82752_1634_1_831 P ec82752_1634_1_124 ec82752_1634_1_242 (nat_lit 3519) (ec82752_1634_1_806 P (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec82752_1634_1_1270 P))) (ec82752_1634_1_837 P (ec82752_1634_1_131 P) ec82752_1634_1_305 (nat_lit 256) (ec82752_1634_1_819 P ec82752_1634_1_46 (ec82752_1634_1_131 P) ec82752_1634_1_290 (ec82752_1634_1_1205 P))) (ec82752_1634_1_1700 P)

theorem ec82752_1634_1_1710 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.mul (Nat.succ (nat_lit 6553599)) ec82752_1634_1_1170) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1447 P C f A j ec82752_1634_1_1170 Bool.false (nat_lit 6553599) (ec82752_1634_1_1699 P C f A j)

theorem ec82752_1634_1_1711 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_805 P) ec82752_1634_1_548 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_805 P) (Nat.add ec82752_1634_1_531 ec82752_1634_1_548) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec82752_1634_1_805 P) ec82752_1634_1_531 ec82752_1634_1_548 Bool.true Bool.false (ec82752_1634_1_1706 P)

theorem ec82752_1634_1_1712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_810 P) ec82752_1634_1_545 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_810 P) (Nat.add ec82752_1634_1_520 ec82752_1634_1_545) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec82752_1634_1_810 P) ec82752_1634_1_520 ec82752_1634_1_545 Bool.true Bool.false (ec82752_1634_1_1709 P)

theorem ec82752_1634_1_1715 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) ec82752_1634_1_1176 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1162 ec82752_1634_1_1176) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1448 P C f A j ec82752_1634_1_1162 ec82752_1634_1_1176 Bool.false Bool.false (ec82752_1634_1_1702 P C f A j)

theorem ec82752_1634_1_1720 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @Eq.{1} Real (ec82752_1634_1_659 P) (ec82752_1634_1_611 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_870 ec82752_1634_1_828) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1449 P C f A j (ec82752_1634_1_611 P) (ec82752_1634_1_659 P) ec82752_1634_1_870 ec82752_1634_1_828 (ec82752_1634_1_1446 P C f A j ec82752_1634_1_405 (ec82752_1634_1_611 P) (ec82752_1634_1_1312 P) (ec82752_1634_1_1533 P C f A j)) (ec82752_1634_1_1555 P C f A j)

theorem ec82752_1634_1_1723 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_870 ec82752_1634_1_828) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1720 P C f A j (ec82752_1634_1_636 P)

theorem ec82752_1634_1_1725 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_1089 ec82752_1634_1_1269) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1403 P ec82752_1634_1_1089 ec82752_1634_1_1269 Bool.false Bool.false (ec82752_1634_1_1410 P ec82752_1634_1_1079 Bool.false (nat_lit 99) (ec82752_1634_1_1411 P (ec82752_1634_1_611 P) (ec82752_1634_1_659 P) ec82752_1634_1_824 ec82752_1634_1_696 (ec82752_1634_1_1397 P ec82752_1634_1_458 (ec82752_1634_1_611 P) (ec82752_1634_1_1356 P) (ec82752_1634_1_1400 P)) (ec82752_1634_1_1399 P ec82752_1634_1_364 (ec82752_1634_1_659 P) (ec82752_1634_1_1282 P) (ec82752_1634_1_1500 P)) (ec82752_1634_1_636 P))) (ec82752_1634_1_1616 P)

theorem ec82752_1634_1_1726 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_805 P) (Nat.add ec82752_1634_1_531 ec82752_1634_1_548) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1711 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec82752_1634_1_805 P) ec82752_1634_1_522 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec82752_1634_1_805 P) (ec82752_1634_1_131 P) (ec82752_1634_1_99 P) ec82752_1634_1_360 ec82752_1634_1_305 (ec82752_1634_1_802 P ec82752_1634_1_79 (ec82752_1634_1_131 P) (ec82752_1634_1_467 P) (ec82752_1634_1_813 P)) (ec82752_1634_1_817 P ec82752_1634_1_46 (ec82752_1634_1_99 P) ec82752_1634_1_290 (ec82752_1634_1_1206 P)) (ec82752_1634_1_1474 P)))

theorem ec82752_1634_1_1727 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_810 P) (Nat.add ec82752_1634_1_520 ec82752_1634_1_545) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1712 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec82752_1634_1_810 P) ec82752_1634_1_511 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec82752_1634_1_810 P) (ec82752_1634_1_131 P) (ec82752_1634_1_99 P) ec82752_1634_1_284 ec82752_1634_1_354 (ec82752_1634_1_806 P ec82752_1634_1_46 (ec82752_1634_1_131 P) ec82752_1634_1_290 (ec82752_1634_1_1205 P)) (ec82752_1634_1_819 P ec82752_1634_1_79 (ec82752_1634_1_99 P) (ec82752_1634_1_492 P) (ec82752_1634_1_815 P)) (ec82752_1634_1_1474 P)))

theorem ec82752_1634_1_1728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @Eq.{1} Real (ec82752_1634_1_611 P) (ec82752_1634_1_108 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_871 ec82752_1634_1_879) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1595 P C f A j (ec82752_1634_1_1442 P C f A j ec82752_1634_1_405 (ec82752_1634_1_611 P) (ec82752_1634_1_1312 P) (ec82752_1634_1_1533 P C f A j))

theorem ec82752_1634_1_1730 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_871 ec82752_1634_1_879) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1728 P C f A j (ec82752_1634_1_1102 P)

theorem ec82752_1634_1_1732 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.mul (Nat.succ (nat_lit 6553599)) ec82752_1634_1_1138) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1447 P C f A j ec82752_1634_1_1138 Bool.false (nat_lit 6553599) (ec82752_1634_1_1723 P C f A j)

theorem ec82752_1634_1_1733 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_1634_1_382 P C f A j) ec82752_1634_1_491) (Nat.add ec82752_1634_1_913 ec82752_1634_1_734) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1452 P C f A j (ec82752_1634_1_382 P C f A j) ec82752_1634_1_491 ec82752_1634_1_913 ec82752_1634_1_734 (ec82752_1634_1_1442 P C f A j ec82752_1634_1_476 (ec82752_1634_1_382 P C f A j) (ec82752_1634_1_1370 P) (ec82752_1634_1_1506 P C f A j)) (ec82752_1634_1_1646 P C f A j)

theorem ec82752_1634_1_1734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_1052 ec82752_1634_1_1046) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1389 P ec82752_1634_1_1052 ec82752_1634_1_1046 Bool.false Bool.false (ec82752_1634_1_1386 P ec82752_1634_1_1042 Bool.false (nat_lit 49) (ec82752_1634_1_1378 P (ec82752_1634_1_660 P) (ec82752_1634_1_596 P) ec82752_1634_1_821 ec82752_1634_1_519 (ec82752_1634_1_1373 P ec82752_1634_1_464 (ec82752_1634_1_660 P) (ec82752_1634_1_1337 P) (ec82752_1634_1_1363 P)) (ec82752_1634_1_1364 P (nat_lit 1) (ec82752_1634_1_596 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709551695800)) (ec82752_1634_1_1523 P)) (ec82752_1634_1_635 P))) (ec82752_1634_1_1577 P)

theorem ec82752_1634_1_1735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_1634_1_168 (ec82752_1634_1_156 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_244 (ec82752_1634_1_673 P) ec82752_1634_1_911 ec82752_1634_1_168 (ec82752_1634_1_156 P) ec82752_1634_1_277 ec82752_1634_1_377 (ec82752_1634_1_837 P ec82752_1634_1_124 ec82752_1634_1_234 (nat_lit 3519) (ec82752_1634_1_819 P (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec82752_1634_1_1270 P))) (ec82752_1634_1_831 P (ec82752_1634_1_99 P) ec82752_1634_1_360 (nat_lit 256) (ec82752_1634_1_806 P ec82752_1634_1_79 (ec82752_1634_1_99 P) (ec82752_1634_1_492 P) (ec82752_1634_1_815 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec82752_1634_1_1727 P)

theorem ec82752_1634_1_1736 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_1634_1_168 (ec82752_1634_1_156 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_244 (ec82752_1634_1_669 P) ec82752_1634_1_929 ec82752_1634_1_168 (ec82752_1634_1_156 P) ec82752_1634_1_277 ec82752_1634_1_358 (ec82752_1634_1_826 P ec82752_1634_1_124 ec82752_1634_1_234 (nat_lit 3519) (ec82752_1634_1_817 P (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec82752_1634_1_1266 P))) (ec82752_1634_1_832 P (ec82752_1634_1_99 P) ec82752_1634_1_284 (nat_lit 256) (ec82752_1634_1_802 P ec82752_1634_1_46 (ec82752_1634_1_99 P) ec82752_1634_1_290 (ec82752_1634_1_1206 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec82752_1634_1_1726 P)

theorem ec82752_1634_1_1739 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.mul (Nat.succ (nat_lit 6553599)) ec82752_1634_1_1160) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1447 P C f A j ec82752_1634_1_1160 Bool.false (nat_lit 6553599) (ec82752_1634_1_1730 P C f A j)

theorem ec82752_1634_1_1740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @LE.le.{0} Real Real.instLE (ec82752_1634_1_617 P) (ec82752_1634_1_70 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_887 ec82752_1634_1_731) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1454 P C f A j (ec82752_1634_1_617 P) (ec82752_1634_1_70 P) ec82752_1634_1_887 ec82752_1634_1_731 (ec82752_1634_1_1446 P C f A j ec82752_1634_1_431 (ec82752_1634_1_617 P) (ec82752_1634_1_1330 P) (ec82752_1634_1_1526 P C f A j)) (ec82752_1634_1_1623 P C f A j)

theorem ec82752_1634_1_1741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) ec82752_1634_1_1320 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_1318 ec82752_1634_1_1320) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1403 P ec82752_1634_1_1318 ec82752_1634_1_1320 Bool.false Bool.true (ec82752_1634_1_1725 P)

theorem ec82752_1634_1_1744 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @LE.le.{0} Real Real.instLE (ec82752_1634_1_447 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_784 ec82752_1634_1_858) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1603 P C f A j (ec82752_1634_1_1540 P C f A j)

theorem ec82752_1634_1_1745 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_784 ec82752_1634_1_858) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1744 P C f A j (ec82752_1634_1_60 P)

theorem ec82752_1634_1_1746 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) ec82752_1634_1_1328 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_1230 ec82752_1634_1_1328) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1389 P ec82752_1634_1_1230 ec82752_1634_1_1328 Bool.false Bool.true (ec82752_1634_1_1734 P)

theorem ec82752_1634_1_1747 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_974 P) (Nat.add ec82752_1634_1_274 ec82752_1634_1_378) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1460 P (ec82752_1634_1_1735 P)

theorem ec82752_1634_1_1748 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_974 P) (Nat.add ec82752_1634_1_274 ec82752_1634_1_378) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1460 P (ec82752_1634_1_1736 P)

theorem ec82752_1634_1_1749 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_974 P) (Nat.mul (Nat.succ (nat_lit 299)) ec82752_1634_1_528) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1094 P (ec82752_1634_1_1747 P)

theorem ec82752_1634_1_1752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_974 P) (Nat.mul (Nat.succ (nat_lit 299)) ec82752_1634_1_528) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1094 P (ec82752_1634_1_1748 P)

theorem ec82752_1634_1_1753 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_974 P) ec82752_1634_1_587 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_974 P) (Nat.add ec82752_1634_1_589 ec82752_1634_1_587) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1208 P (ec82752_1634_1_1749 P)

theorem ec82752_1634_1_1754 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_974 P) ec82752_1634_1_587 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_974 P) (Nat.add ec82752_1634_1_589 ec82752_1634_1_587) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1208 P (ec82752_1634_1_1752 P)

theorem ec82752_1634_1_1755 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) ec82752_1634_1_1122 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1168 ec82752_1634_1_1122) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1448 P C f A j ec82752_1634_1_1168 ec82752_1634_1_1122 Bool.false Bool.false (ec82752_1634_1_1739 P C f A j)

theorem ec82752_1634_1_1758 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.mul (Nat.succ (nat_lit 63025970899)) ec82752_1634_1_1106) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1447 P C f A j ec82752_1634_1_1106 Bool.false (nat_lit 63025970899) (ec82752_1634_1_1745 P C f A j)

theorem ec82752_1634_1_1759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_974 P) (Nat.add ec82752_1634_1_589 ec82752_1634_1_587) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1753 P (ec82752_1634_1_1458 P)

theorem ec82752_1634_1_1760 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_974 P) (Nat.add ec82752_1634_1_589 ec82752_1634_1_587) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1754 P (ec82752_1634_1_1458 P)

theorem ec82752_1634_1_1762 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_1101 ec82752_1634_1_1149) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1626 P (ec82752_1634_1_1426 P ec82752_1634_1_1115 Bool.false (nat_lit 19660799) (ec82752_1634_1_1429 P (ec82752_1634_1_547 P) (ec82752_1634_1_617 P) ec82752_1634_1_846 ec82752_1634_1_842 (ec82752_1634_1_1419 P ec82752_1634_1_433 (ec82752_1634_1_547 P) (ec82752_1634_1_1306 P) (ec82752_1634_1_1495 P)) (ec82752_1634_1_1421 P ec82752_1634_1_407 (ec82752_1634_1_617 P) (ec82752_1634_1_1276 P) (ec82752_1634_1_1503 P)) (ec82752_1634_1_581 P)))

theorem ec82752_1634_1_1763 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @LE.le.{0} Real Real.instLE (ec82752_1634_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_1634_1_382 P C f A j) ec82752_1634_1_491) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_984 ec82752_1634_1_1134) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1454 P C f A j (ec82752_1634_1_818 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_1634_1_382 P C f A j) ec82752_1634_1_491) ec82752_1634_1_984 ec82752_1634_1_1134 (ec82752_1634_1_1446 P C f A j ec82752_1634_1_574 (ec82752_1634_1_818 P) (ec82752_1634_1_1437 P C f A j) (ec82752_1634_1_1445 P C f A j)) (ec82752_1634_1_1733 P C f A j)

theorem ec82752_1634_1_1764 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_1634_1_164 (ec82752_1634_1_499 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1465 P (ec82752_1634_1_1759 P)

theorem ec82752_1634_1_1765 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_1634_1_164 (ec82752_1634_1_499 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1465 P (ec82752_1634_1_1760 P)

theorem ec82752_1634_1_1766 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_1634_1_659 P) (ec82752_1634_1_70 P))) (Nat.add ec82752_1634_1_835 ec82752_1634_1_732) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1582 P C f A j (ec82752_1634_1_1622 P C f A j)

theorem ec82752_1634_1_1767 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) ec82752_1634_1_1263 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_1271 ec82752_1634_1_1263) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1428 P ec82752_1634_1_1271 ec82752_1634_1_1263 Bool.false Bool.false (ec82752_1634_1_1762 P)

theorem ec82752_1634_1_1768 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_1114 ec82752_1634_1_1093) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1618 P (ec82752_1634_1_1590 P)

theorem ec82752_1634_1_1769 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec82752_1634_1_471 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_1634_1_447 P) ec82752_1634_1_181) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_779 ec82752_1634_1_1033) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1425 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec82752_1634_1_471 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_1634_1_447 P) ec82752_1634_1_181) ec82752_1634_1_779 ec82752_1634_1_1033 (ec82752_1634_1_1424 P (ec82752_1634_1_471 P) ec82752_1634_1_769 (nat_lit 65536) (ec82752_1634_1_1419 P ec82752_1634_1_363 (ec82752_1634_1_471 P) (ec82752_1634_1_1227 P) (ec82752_1634_1_1512 P))) (ec82752_1634_1_1694 P)

theorem ec82752_1634_1_1770 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_779 ec82752_1634_1_1033) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1769 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec82752_1634_1_447 P)).2.1 (ec82752_1634_1_316 P))

theorem ec82752_1634_1_1771 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1116 P) (Nat.add ec82752_1634_1_357 ec82752_1634_1_442) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1147 P ec82752_1634_1_164 (ec82752_1634_1_499 P) ec82752_1634_1_357 ec82752_1634_1_442 (ec82752_1634_1_1135 P ec82752_1634_1_124 ec82752_1634_1_289 (nat_lit 263925) (ec82752_1634_1_1121 P (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec82752_1634_1_1433 P))) (ec82752_1634_1_1143 P (ec82752_1634_1_471 P) ec82752_1634_1_420 (nat_lit 64) (ec82752_1634_1_1118 P ec82752_1634_1_155 (ec82752_1634_1_471 P) ec82752_1634_1_895 (ec82752_1634_1_1119 P))) (ec82752_1634_1_1764 P)

theorem ec82752_1634_1_1772 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (ec82752_1634_1_788 P) ec82752_1634_1_768 → @Eq.{1} Real (ec82752_1634_1_788 P) (ec82752_1634_1_733 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1082 ec82752_1634_1_768) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1449 P C f A j (ec82752_1634_1_733 P) (ec82752_1634_1_788 P) ec82752_1634_1_1082 ec82752_1634_1_768 (ec82752_1634_1_1766 P C f A j)

theorem ec82752_1634_1_1773 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1116 P) (Nat.mul (Nat.succ (nat_lit 9)) ec82752_1634_1_648) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1145 P ec82752_1634_1_648 Bool.true (nat_lit 9) (ec82752_1634_1_1771 P)

theorem ec82752_1634_1_1774 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1120 P) (Nat.add ec82752_1634_1_357 ec82752_1634_1_406) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1144 P ec82752_1634_1_164 (ec82752_1634_1_499 P) ec82752_1634_1_357 ec82752_1634_1_406 (ec82752_1634_1_1141 P ec82752_1634_1_124 ec82752_1634_1_289 (nat_lit 263925) (ec82752_1634_1_1132 P (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec82752_1634_1_1434 P))) (ec82752_1634_1_1140 P (ec82752_1634_1_471 P) ec82752_1634_1_395 (nat_lit 64) (ec82752_1634_1_1124 P ec82752_1634_1_110 (ec82752_1634_1_471 P) ec82752_1634_1_494 (ec82752_1634_1_1316 P))) (ec82752_1634_1_1765 P)

theorem ec82752_1634_1_1775 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1116 P) ec82752_1634_1_400 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1116 P) (Nat.add ec82752_1634_1_692 ec82752_1634_1_400) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1139 P ec82752_1634_1_692 ec82752_1634_1_400 Bool.true Bool.true (ec82752_1634_1_1773 P)

theorem ec82752_1634_1_1776 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1120 P) (Nat.mul (Nat.succ (nat_lit 9)) ec82752_1634_1_606) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1133 P ec82752_1634_1_606 Bool.true (nat_lit 9) (ec82752_1634_1_1774 P)

theorem ec82752_1634_1_1777 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1120 P) ec82752_1634_1_400 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1120 P) (Nat.add ec82752_1634_1_657 ec82752_1634_1_400) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1142 P ec82752_1634_1_657 ec82752_1634_1_400 Bool.true Bool.true (ec82752_1634_1_1776 P)

theorem ec82752_1634_1_1779 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1179 ec82752_1634_1_1203) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1679 P C f A j (ec82752_1634_1_1447 P C f A j ec82752_1634_1_1197 Bool.false (nat_lit 99) (ec82752_1634_1_1451 P C f A j (ec82752_1634_1_600 P) (ec82752_1634_1_552 P) ec82752_1634_1_944 ec82752_1634_1_976 (ec82752_1634_1_1446 P C f A j ec82752_1634_1_515 (ec82752_1634_1_600 P) (ec82752_1634_1_1412 P C f A j) (ec82752_1634_1_1496 P C f A j)) (ec82752_1634_1_1442 P C f A j ec82752_1634_1_537 (ec82752_1634_1_552 P) (ec82752_1634_1_1431 P C f A j) (ec82752_1634_1_1481 P C f A j)) (ec82752_1634_1_579 P)))

theorem ec82752_1634_1_1780 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1116 P) (Nat.add ec82752_1634_1_692 ec82752_1634_1_400) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1775 P (ec82752_1634_1_1145 P ec82752_1634_1_330 Bool.true (nat_lit 2610577) (ec82752_1634_1_1147 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_1634_1_124 (nat_lit 0) ec82752_1634_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec82752_1634_1_1116 P)) (ec82752_1634_1_1438 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec82752_1634_1_1782 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1120 P) (Nat.add ec82752_1634_1_657 ec82752_1634_1_400) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1777 P (ec82752_1634_1_1133 P ec82752_1634_1_330 Bool.true (nat_lit 2610577) (ec82752_1634_1_1144 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_1634_1_124 (nat_lit 0) ec82752_1634_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec82752_1634_1_1120 P)) (ec82752_1634_1_1439 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec82752_1634_1_1784 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_1080 ec82752_1634_1_1241) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1389 P ec82752_1634_1_1080 ec82752_1634_1_1241 Bool.false Bool.false (ec82752_1634_1_1386 P ec82752_1634_1_1071 Bool.false (nat_lit 249) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec82752_1634_1_1365 P) (ec82752_1634_1_447 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_1634_1_727 ec82752_1634_1_749 (ec82752_1634_1_1373 P ec82752_1634_1_384 (ec82752_1634_1_447 P) (ec82752_1634_1_1283 P) (ec82752_1634_1_1491 P)) (ec82752_1634_1_1490 P) (ec82752_1634_1_60 P))) (ec82752_1634_1_1718 P)

theorem ec82752_1634_1_1785 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) ec82752_1634_1_1286 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1294 ec82752_1634_1_1286) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1448 P C f A j ec82752_1634_1_1294 ec82752_1634_1_1286 Bool.false Bool.false (ec82752_1634_1_1779 P C f A j)

theorem ec82752_1634_1_1786 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @LT.lt.{0} Real Real.instLT ec82752_1634_1_165 (ec82752_1634_1_447 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_671 ec82752_1634_1_792) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1677 P C f A j (ec82752_1634_1_1584 P C f A j)

theorem ec82752_1634_1_1787 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1116 P) (Nat.add ec82752_1634_1_904 ec82752_1634_1_899) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1139 P ec82752_1634_1_904 ec82752_1634_1_899 Bool.true Bool.true (ec82752_1634_1_1139 P ec82752_1634_1_422 ec82752_1634_1_662 Bool.false Bool.true (ec82752_1634_1_1145 P ec82752_1634_1_374 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec82752_1634_1_1116 P) ec82752_1634_1_175 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_1634_1_353 (nat_lit 0) (ec82752_1634_1_1121 P ec82752_1634_1_37 ec82752_1634_1_175 ec82752_1634_1_313 (ec82752_1634_1_1391 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec82752_1634_1_1116 P)) ec82752_1634_1_323)) (ec82752_1634_1_1145 P ec82752_1634_1_605 Bool.true (nat_lit 4095) (ec82752_1634_1_1147 P ec82752_1634_1_488 ec82752_1634_1_178 ec82752_1634_1_411 ec82752_1634_1_347 (ec82752_1634_1_1135 P ec82752_1634_1_456 ec82752_1634_1_398 (nat_lit 10) (ec82752_1634_1_1121 P ec82752_1634_1_110 ec82752_1634_1_456 ec82752_1634_1_494 (ec82752_1634_1_1317 P))) (ec82752_1634_1_1143 P ec82752_1634_1_124 ec82752_1634_1_261 (nat_lit 7) (ec82752_1634_1_1438 P)) ec82752_1634_1_1468))) (ec82752_1634_1_1780 P)

theorem ec82752_1634_1_1788 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1120 P) (Nat.add ec82752_1634_1_914 ec82752_1634_1_892) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1142 P ec82752_1634_1_914 ec82752_1634_1_892 Bool.true Bool.true (ec82752_1634_1_1142 P ec82752_1634_1_422 ec82752_1634_1_691 Bool.false Bool.true (ec82752_1634_1_1133 P ec82752_1634_1_374 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec82752_1634_1_1120 P) ec82752_1634_1_175 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_1634_1_353 (nat_lit 0) (ec82752_1634_1_1132 P ec82752_1634_1_37 ec82752_1634_1_175 ec82752_1634_1_313 (ec82752_1634_1_1392 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec82752_1634_1_1120 P)) ec82752_1634_1_323)) (ec82752_1634_1_1133 P ec82752_1634_1_653 Bool.true (nat_lit 4095) (ec82752_1634_1_1144 P ec82752_1634_1_488 ec82752_1634_1_178 ec82752_1634_1_445 ec82752_1634_1_347 (ec82752_1634_1_1141 P ec82752_1634_1_456 ec82752_1634_1_404 (nat_lit 10) (ec82752_1634_1_1132 P ec82752_1634_1_155 ec82752_1634_1_456 (ec82752_1634_1_907 P) (ec82752_1634_1_1126 P))) (ec82752_1634_1_1140 P ec82752_1634_1_124 ec82752_1634_1_261 (nat_lit 7) (ec82752_1634_1_1439 P)) ec82752_1634_1_1468))) (ec82752_1634_1_1782 P)

theorem ec82752_1634_1_1789 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_1067 ec82752_1634_1_1231) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1376 P ec82752_1634_1_1067 ec82752_1634_1_1231 Bool.false Bool.false (ec82752_1634_1_1377 P ec82752_1634_1_1059 Bool.false (nat_lit 149) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec82752_1634_1_1369 P) (ec82752_1634_1_447 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_1634_1_706 ec82752_1634_1_723 (ec82752_1634_1_1367 P ec82752_1634_1_331 (ec82752_1634_1_447 P) (ec82752_1634_1_1240 P) (ec82752_1634_1_1497 P)) (ec82752_1634_1_1498 P) (ec82752_1634_1_60 P))) (ec82752_1634_1_1743 P)

theorem ec82752_1634_1_1790 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @LT.lt.{0} Real Real.instLT ec82752_1634_1_477 ec82752_1634_1_189 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_725 ec82752_1634_1_686) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1657 P C f A j (ec82752_1634_1_1666 P C f A j)

theorem ec82752_1634_1_1791 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_725 ec82752_1634_1_686) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1790 P C f A j OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec82752_1634_1_1792 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_1634_1_759 P) ec82752_1634_1_181) (Nat.add ec82752_1634_1_684 ec82752_1634_1_685) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1658 P C f A j (ec82752_1634_1_1667 P C f A j)

theorem ec82752_1634_1_1793 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1193 ec82752_1634_1_717) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1635 P C f A j (ec82752_1634_1_1689 P C f A j)

theorem ec82752_1634_1_1794 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) ec82752_1634_1_1131 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1055 ec82752_1634_1_1131) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1448 P C f A j ec82752_1634_1_1055 ec82752_1634_1_1131 Bool.true Bool.false (ec82752_1634_1_1791 P C f A j)

theorem ec82752_1634_1_1795 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_1634_1_621 (ec82752_1634_1_471 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_283 (ec82752_1634_1_1078 P) (Nat.add ec82752_1634_1_904 ec82752_1634_1_899) ec82752_1634_1_621 (ec82752_1634_1_471 P) (ec82752_1634_1_371 ec82752_1634_1_406) ec82752_1634_1_404 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec82752_1634_1_1116 P) ec82752_1634_1_175 ec82752_1634_1_493 ec82752_1634_1_333 ec82752_1634_1_406 (ec82752_1634_1_1118 P ec82752_1634_1_37 ec82752_1634_1_175 ec82752_1634_1_313 (ec82752_1634_1_1391 P)) (ec82752_1634_1_1143 P ec82752_1634_1_456 ec82752_1634_1_395 (nat_lit 64) (ec82752_1634_1_1118 P ec82752_1634_1_110 ec82752_1634_1_456 ec82752_1634_1_494 (ec82752_1634_1_1317 P)))) (ec82752_1634_1_1121 P ec82752_1634_1_155 (ec82752_1634_1_471 P) ec82752_1634_1_895 (ec82752_1634_1_1119 P)) (nat_lit 639) (@Eq.refl.{1} Bool Bool.true) (ec82752_1634_1_1787 P)

theorem ec82752_1634_1_1796 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_1634_1_621 (ec82752_1634_1_471 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_283 (ec82752_1634_1_1075 P) (Nat.add ec82752_1634_1_914 ec82752_1634_1_892) ec82752_1634_1_621 (ec82752_1634_1_471 P) (ec82752_1634_1_371 ec82752_1634_1_442) ec82752_1634_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec82752_1634_1_1120 P) ec82752_1634_1_175 ec82752_1634_1_493 ec82752_1634_1_333 ec82752_1634_1_442 (ec82752_1634_1_1124 P ec82752_1634_1_37 ec82752_1634_1_175 ec82752_1634_1_313 (ec82752_1634_1_1392 P)) (ec82752_1634_1_1140 P ec82752_1634_1_456 ec82752_1634_1_420 (nat_lit 64) (ec82752_1634_1_1124 P ec82752_1634_1_155 ec82752_1634_1_456 (ec82752_1634_1_907 P) (ec82752_1634_1_1126 P)))) (ec82752_1634_1_1132 P ec82752_1634_1_110 (ec82752_1634_1_471 P) ec82752_1634_1_494 (ec82752_1634_1_1316 P)) (nat_lit 639) (@Eq.refl.{1} Bool Bool.true) (ec82752_1634_1_1788 P)

theorem ec82752_1634_1_1797 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) ec82752_1634_1_1256 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1237 ec82752_1634_1_1256) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1448 P C f A j ec82752_1634_1_1237 ec82752_1634_1_1256 Bool.true Bool.true (ec82752_1634_1_1793 P C f A j)

theorem ec82752_1634_1_1798 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec82752_1634_1_447 P) ec82752_1634_1_165 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1476 P (ec82752_1634_1_1795 P)

theorem ec82752_1634_1_1799 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_1634_1_165 (ec82752_1634_1_447 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_563 P (ec82752_1634_1_1798 P)

theorem ec82752_1634_1_1800 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec82752_1634_1_447 P) ec82752_1634_1_165 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1476 P (ec82752_1634_1_1796 P)

theorem ec82752_1634_1_1801 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_1634_1_165 (ec82752_1634_1_447 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_563 P (ec82752_1634_1_1800 P)

theorem ec82752_1634_1_1802 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_985 ec82752_1634_1_1250) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1669 P (ec82752_1634_1_1703 P)

theorem ec82752_1634_1_1804 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1185 ec82752_1634_1_1155) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1672 P C f A j (ec82752_1634_1_1732 P C f A j)

theorem ec82752_1634_1_1805 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @Eq.{1} Real (ec82752_1634_1_788 P) (ec82752_1634_1_733 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1082 ec82752_1634_1_768) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1772 P C f A j (ec82752_1634_1_1606 P C f A j)

theorem ec82752_1634_1_1807 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1162 ec82752_1634_1_1176) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1715 P C f A j (ec82752_1634_1_1710 P C f A j)

theorem ec82752_1634_1_1808 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) ec82752_1634_1_1277 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1289 ec82752_1634_1_1277) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1448 P C f A j ec82752_1634_1_1289 ec82752_1634_1_1277 Bool.false Bool.false (ec82752_1634_1_1804 P C f A j)

theorem ec82752_1634_1_1811 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_556 ec82752_1634_1_736) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1564 P (ec82752_1634_1_1799 P)

theorem ec82752_1634_1_1813 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.mul (Nat.succ (nat_lit 249)) ec82752_1634_1_1035) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1386 P ec82752_1634_1_1035 Bool.true (nat_lit 249) (ec82752_1634_1_1811 P)

theorem ec82752_1634_1_1814 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @LT.lt.{0} Real Real.instLT (ec82752_1634_1_838 P) (ec82752_1634_1_882 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_783 ec82752_1634_1_1043) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1633 P C f A j (ec82752_1634_1_1792 P C f A j)

theorem ec82752_1634_1_1816 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_532 ec82752_1634_1_702) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1592 P (ec82752_1634_1_1799 P)

theorem ec82752_1634_1_1817 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.mul (Nat.succ (nat_lit 149)) ec82752_1634_1_1012) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1377 P ec82752_1634_1_1012 Bool.true (nat_lit 149) (ec82752_1634_1_1816 P)

theorem ec82752_1634_1_1819 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_542 ec82752_1634_1_729) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1609 P (ec82752_1634_1_1801 P)

theorem ec82752_1634_1_1821 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.mul (Nat.succ (nat_lit 199)) ec82752_1634_1_1024) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1410 P ec82752_1634_1_1024 Bool.true (nat_lit 199) (ec82752_1634_1_1819 P)

theorem ec82752_1634_1_1823 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1420 P) (Nat.add ec82752_1634_1_1271 ec82752_1634_1_1263) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1767 P (ec82752_1634_1_1768 P)

theorem ec82752_1634_1_1824 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_1154 ec82752_1634_1_1304) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1750 P (ec82752_1634_1_1784 P)

theorem ec82752_1634_1_1825 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) ec82752_1634_1_1413 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1365 P) (Nat.add ec82752_1634_1_1352 ec82752_1634_1_1413) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1389 P ec82752_1634_1_1352 ec82752_1634_1_1413 Bool.true Bool.true (ec82752_1634_1_1824 P)

theorem ec82752_1634_1_1830 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_1113 ec82752_1634_1_1296) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1761 P (ec82752_1634_1_1789 P)

theorem ec82752_1634_1_1832 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1055 ec82752_1634_1_1131) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1794 P C f A j (ec82752_1634_1_1758 P C f A j)

theorem ec82752_1634_1_1833 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) ec82752_1634_1_1415 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1369 P) (Nat.add ec82752_1634_1_1336 ec82752_1634_1_1415) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1376 P ec82752_1634_1_1336 ec82752_1634_1_1415 Bool.true Bool.true (ec82752_1634_1_1830 P)

theorem ec82752_1634_1_1836 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_671 ec82752_1634_1_792) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1786 P C f A j (ec82752_1634_1_1801 P)

theorem ec82752_1634_1_1837 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.mul (Nat.succ (nat_lit 63025970899)) ec82752_1634_1_1063) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1447 P C f A j ec82752_1634_1_1063 Bool.true (nat_lit 63025970899) (ec82752_1634_1_1836 P C f A j)

theorem ec82752_1634_1_1838 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) ec82752_1634_1_1246 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1073 ec82752_1634_1_1246) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1448 P C f A j ec82752_1634_1_1073 ec82752_1634_1_1246 Bool.true Bool.false (ec82752_1634_1_1837 P C f A j)

theorem ec82752_1634_1_1840 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1294 ec82752_1634_1_1286) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1785 P C f A j (ec82752_1634_1_1807 P C f A j)

theorem ec82752_1634_1_1848 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1237 ec82752_1634_1_1256) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1797 P C f A j (ec82752_1634_1_1832 P C f A j)

theorem ec82752_1634_1_1849 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) ec82752_1634_1_1395 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1338 ec82752_1634_1_1395) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1448 P C f A j ec82752_1634_1_1338 ec82752_1634_1_1395 Bool.true Bool.false (ec82752_1634_1_1848 P C f A j)

theorem ec82752_1634_1_1857 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1338 ec82752_1634_1_1395) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1849 P C f A j (ec82752_1634_1_1840 P C f A j)

theorem ec82752_1634_1_1858 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) ec82752_1634_1_1463 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add ec82752_1634_1_1461 ec82752_1634_1_1463) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_1634_1_1448 P C f A j ec82752_1634_1_1461 ec82752_1634_1_1463 Bool.true Bool.true (ec82752_1634_1_1857 P C f A j)

theorem ec82752_1634_1_1927 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (ec82752_1634_1_4 P)), @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@ite.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@Eq.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (ec82752_1634_1_1881 P i) g (ec82752_1634_1_1890 P g i)) (ec82752_1634_1_1890 P g i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (ec82752_1634_1_4 P)) (hi : @Ne.{1} (Fin (ec82752_1634_1_4 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @ec82752_1634_1_1911 P i hi (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) g (ec82752_1634_1_1890 P g i)

theorem ec82752_1634_1_1929 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (ec82752_1634_1_4 P)) {a₁ a₂ : ZMod (ec82752_1634_1_1884 P i)} (f : ZMod (ec82752_1634_1_1884 P i) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)), @Eq.{1} (ZMod (ec82752_1634_1_1884 P i)) a₁ a₂ → @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (f a₁) (f a₂) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (ec82752_1634_1_4 P)) ↦ @ec82752_1634_1_1902 P i (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i))

theorem ec82752_1634_1_1984 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) {b c : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)}, @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1981 P C f A g k t j i) b → @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) b c → @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1981 P C f A g k t j i) c :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ @ec82752_1634_1_1919 P i (ec82752_1634_1_1981 P C f A g k t j i)

theorem ec82752_1634_1_1985 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) {b c : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)}, @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1982 P C f A g k t j i) b → @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) b c → @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (ec82752_1634_1_1982 P C f A g k t j i) c :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ @ec82752_1634_1_1919 P i (ec82752_1634_1_1982 P C f A g k t j i)

@[reducible] noncomputable def ec82752_2503_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_53

@[reducible] noncomputable def ec82752_2503_1_64 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_53

@[reducible] noncomputable def ec82752_2503_1_71 :
    Nat :=
  ec82752_2503_1_64 (nat_lit 1)

@[reducible] noncomputable def ec82752_2503_1_76 :
    Nat :=
  ec82752_2503_1_57 (nat_lit 1)

@[reducible] noncomputable def ec82752_2503_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_78

@[reducible] noncomputable def ec82752_2503_1_108 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_78

@[reducible] noncomputable def ec82752_2503_1_113 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec82752_2503_1_71

@[reducible] noncomputable def ec82752_2503_1_124 :
    Nat :=
  ec82752_2503_1_99 (nat_lit 1)

@[reducible] noncomputable def ec82752_2503_1_126 :
    Nat :=
  ec82752_2503_1_108 (nat_lit 1)

@[reducible] noncomputable def ec82752_2503_1_132 :
    Nat :=
  Nat.add (nat_lit 0) ec82752_2503_1_76

@[reducible] noncomputable def ec82752_2503_1_135 :
    Nat :=
  ec82752_2503_1_57 ec82752_2503_1_6

@[reducible] noncomputable def ec82752_2503_1_138 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_127

@[reducible] noncomputable def ec82752_2503_1_139 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_127

@[reducible] noncomputable def ec82752_2503_1_142 :
    Nat :=
  Nat.mul (nat_lit 3519) ec82752_2503_1_126

@[reducible] noncomputable def ec82752_2503_1_149 :
    Nat :=
  ec82752_2503_1_138 (nat_lit 1)

@[reducible] noncomputable def ec82752_2503_1_155 :
    Nat :=
  ec82752_2503_1_139 (nat_lit 1)

@[reducible] noncomputable def ec82752_2503_1_160 :
    Nat :=
  ec82752_2503_1_99 ec82752_2503_1_25

@[reducible] noncomputable def ec82752_2503_1_172 :
    Nat :=
  ec82752_2503_1_108 ec82752_2503_1_25

@[reducible] noncomputable def ec82752_2503_1_176 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec82752_2503_1_132

@[reducible] noncomputable def ec82752_2503_1_179 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_159

@[reducible] noncomputable def ec82752_2503_1_180 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_159

@[reducible] noncomputable def ec82752_2503_1_185 :
    Nat :=
  Nat.mul (nat_lit 7) ec82752_2503_1_155

@[reducible] noncomputable def ec82752_2503_1_188 :
    Nat :=
  ec82752_2503_1_138 ec82752_2503_1_12

@[reducible] noncomputable def ec82752_2503_1_194 :
    Nat :=
  Nat.mul (nat_lit 300) ec82752_2503_1_172

@[reducible] noncomputable def ec82752_2503_1_196 :
    Nat :=
  Nat.mul (nat_lit 256) ec82752_2503_1_160

@[reducible] noncomputable def ec82752_2503_1_197 :
    Nat :=
  ec82752_2503_1_180 (nat_lit 1)

@[reducible] noncomputable def ec82752_2503_1_200 :
    Nat :=
  ec82752_2503_1_108 ec82752_2503_1_41

@[reducible] noncomputable def ec82752_2503_1_201 :
    Nat :=
  ec82752_2503_1_179 (nat_lit 1)

@[reducible] noncomputable def ec82752_2503_1_204 :
    Nat :=
  ec82752_2503_1_99 ec82752_2503_1_41

@[reducible] noncomputable def ec82752_2503_1_207 :
    Nat :=
  ec82752_2503_1_139 ec82752_2503_1_12

@[reducible] noncomputable def ec82752_2503_1_209 :
    Nat :=
  Nat.mul (nat_lit 263925) ec82752_2503_1_149

@[reducible] noncomputable def ec82752_2503_1_210 :
    Nat :=
  Nat.add (nat_lit 0) ec82752_2503_1_155

@[reducible] noncomputable def ec82752_2503_1_214 :
    Nat :=
  ec82752_2503_1_180 ec82752_2503_1_19

@[reducible] noncomputable def ec82752_2503_1_215 :
    Nat :=
  ec82752_2503_1_179 ec82752_2503_1_19

@[reducible] noncomputable def ec82752_2503_1_219 :
    Nat :=
  ec82752_2503_1_139 ec82752_2503_1_39

@[reducible] noncomputable def ec82752_2503_1_221 :
    Nat :=
  ec82752_2503_1_138 ec82752_2503_1_39

@[reducible] noncomputable def ec82752_2503_1_225 :
    Nat :=
  Nat.add ec82752_2503_1_188 (nat_lit 0)

@[reducible] noncomputable def ec82752_2503_1_226 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2610577)) ec82752_2503_1_210

@[reducible] noncomputable def ec82752_2503_1_230 :
    Nat :=
  Nat.mul (nat_lit 10) ec82752_2503_1_221

@[reducible] noncomputable def ec82752_2503_1_231 :
    Nat :=
  ec82752_2503_1_139 ec82752_2503_1_83

@[reducible] noncomputable def ec82752_2503_1_233 :
    Nat :=
  Nat.mul (nat_lit 64) ec82752_2503_1_219

@[reducible] noncomputable def ec82752_2503_1_234 :
    Nat :=
  ec82752_2503_1_180 ec82752_2503_1_54

@[reducible] noncomputable def ec82752_2503_1_237 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec82752_2503_1_225

@[reducible] noncomputable def ec82752_2503_1_242 :
    Nat :=
  Nat.add ec82752_2503_1_113 ec82752_2503_1_135

@[reducible] noncomputable def ec82752_2503_1_243 :
    Nat :=
  ec82752_2503_1_179 ec82752_2503_1_74

@[reducible] noncomputable def ec82752_2503_1_244 :
    Nat :=
  Nat.mul (nat_lit 64) ec82752_2503_1_231

@[reducible] noncomputable def ec82752_2503_1_245 :
    Nat :=
  ec82752_2503_1_180 ec82752_2503_1_74

@[reducible] noncomputable def ec82752_2503_1_250 :
    Nat :=
  ec82752_2503_1_179 ec82752_2503_1_128

@[reducible] noncomputable def ec82752_2503_1_255 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_249

@[reducible] noncomputable def ec82752_2503_1_256 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_249

@[reducible] noncomputable def ec82752_2503_1_261 :
    Nat :=
  ec82752_2503_1_255 (nat_lit 1)

@[reducible] noncomputable def ec82752_2503_1_264 :
    Nat :=
  ec82752_2503_1_256 (nat_lit 1)

@[reducible] noncomputable def ec82752_2503_1_270 :
    Nat :=
  ec82752_2503_1_256 ec82752_2503_1_4

@[reducible] noncomputable def ec82752_2503_1_275 :
    Nat :=
  Nat.add ec82752_2503_1_142 ec82752_2503_1_196

@[reducible] noncomputable def ec82752_2503_1_277 :
    Nat :=
  ec82752_2503_1_255 ec82752_2503_1_4

@[reducible] noncomputable def ec82752_2503_1_281 :
    Nat :=
  ec82752_2503_1_255 ec82752_2503_1_56

@[reducible] noncomputable def ec82752_2503_1_282 :
    Nat :=
  Nat.add ec82752_2503_1_194 ec82752_2503_1_204

@[reducible] noncomputable def ec82752_2503_1_284 :
    Nat :=
  ec82752_2503_1_256 ec82752_2503_1_56

@[reducible] noncomputable def ec82752_2503_1_286 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec82752_2503_1_270

@[reducible] noncomputable def ec82752_2503_1_289 :
    Nat :=
  Nat.add (nat_lit 0) ec82752_2503_1_277

@[reducible] noncomputable def ec82752_2503_1_294 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec82752_2503_1_275

@[reducible] noncomputable def ec82752_2503_1_299 :
    Nat :=
  Nat.add ec82752_2503_1_201 ec82752_2503_1_214

@[reducible] noncomputable def ec82752_2503_1_300 :
    Nat :=
  ec82752_2503_1_255 ec82752_2503_1_88

@[reducible] noncomputable def ec82752_2503_1_302 :
    Nat :=
  ec82752_2503_1_256 ec82752_2503_1_88

@[reducible] noncomputable def ec82752_2503_1_303 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 461168601842738790399)) ec82752_2503_1_289

@[reducible] noncomputable def ec82752_2503_1_307 :
    Nat :=
  ec82752_2503_1_24 ec82752_2503_1_282

@[reducible] noncomputable def ec82752_2503_1_312 :
    Nat :=
  ec82752_2503_1_256 ec82752_2503_1_118

@[reducible] noncomputable def ec82752_2503_1_314 :
    Nat :=
  Nat.add ec82752_2503_1_230 ec82752_2503_1_185

@[reducible] noncomputable def ec82752_2503_1_316 :
    Nat :=
  ec82752_2503_1_255 ec82752_2503_1_118

@[reducible] noncomputable def ec82752_2503_1_323 :
    Nat :=
  ec82752_2503_1_255 ec82752_2503_1_170

@[reducible] noncomputable def ec82752_2503_1_324 :
    Nat :=
  ec82752_2503_1_256 ec82752_2503_1_170

@[reducible] noncomputable def ec82752_2503_1_325 :
    Nat :=
  Nat.add ec82752_2503_1_209 ec82752_2503_1_244

@[reducible] noncomputable def ec82752_2503_1_326 :
    Nat :=
  Nat.mul (nat_lit 385) ec82752_2503_1_312

@[reducible] noncomputable def ec82752_2503_1_327 :
    Nat :=
  Nat.add ec82752_2503_1_215 ec82752_2503_1_234

@[reducible] noncomputable def ec82752_2503_1_329 :
    Nat :=
  Nat.add ec82752_2503_1_243 ec82752_2503_1_197

@[reducible] noncomputable def ec82752_2503_1_330 :
    Nat :=
  Nat.mul (nat_lit 360) ec82752_2503_1_316

@[reducible] noncomputable def ec82752_2503_1_333 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4095)) ec82752_2503_1_314

@[reducible] noncomputable def ec82752_2503_1_335 :
    Nat :=
  ec82752_2503_1_256 ec82752_2503_1_189

@[reducible] noncomputable def ec82752_2503_1_338 :
    Nat :=
  ec82752_2503_1_255 ec82752_2503_1_189

@[reducible] noncomputable def ec82752_2503_1_344 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec82752_2503_1_325

@[reducible] noncomputable def ec82752_2503_1_346 :
    Nat :=
  ec82752_2503_1_256 ec82752_2503_1_216

@[reducible] noncomputable def ec82752_2503_1_349 :
    Nat :=
  ec82752_2503_1_255 ec82752_2503_1_216

@[reducible] noncomputable def ec82752_2503_1_350 :
    Nat :=
  ec82752_2503_1_255 ec82752_2503_1_235

@[reducible] noncomputable def ec82752_2503_1_351 :
    Nat :=
  ec82752_2503_1_256 ec82752_2503_1_235

@[reducible] noncomputable def ec82752_2503_1_357 :
    Nat :=
  ec82752_2503_1_256 ec82752_2503_1_239

@[reducible] noncomputable def ec82752_2503_1_360 :
    Nat :=
  Nat.add ec82752_2503_1_250 ec82752_2503_1_245

@[reducible] noncomputable def ec82752_2503_1_363 :
    Nat :=
  ec82752_2503_1_255 ec82752_2503_1_239

theorem ec82752_2503_1_391 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec82752_2503_1_53 ec82752_2503_1_362 ec82752_2503_1_53 ec82752_2503_1_362 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec82752_2503_1_53 ec82752_2503_1_362

theorem ec82752_2503_1_392 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec82752_2503_1_53 ec82752_2503_1_362 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec82752_2503_1_53 ec82752_2503_1_362) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_53 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec82752_2503_1_53 ec82752_2503_1_362

theorem ec82752_2503_1_394 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec82752_2503_1_53 ec82752_2503_1_362 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec82752_2503_1_53 ec82752_2503_1_362) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_53 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec82752_2503_1_53 ec82752_2503_1_362

@[reducible] noncomputable def ec82752_2503_1_403 :
    Nat :=
  Nat.add ec82752_2503_1_344 ec82752_2503_1_226

@[reducible] noncomputable def ec82752_2503_1_404 :
    Nat :=
  Nat.add ec82752_2503_1_237 ec82752_2503_1_333

@[reducible] noncomputable def ec82752_2503_1_421 :
    Nat :=
  Nat.add ec82752_2503_1_264 ec82752_2503_1_326

@[reducible] noncomputable def ec82752_2503_1_428 :
    Nat :=
  Nat.add ec82752_2503_1_286 ec82752_2503_1_300

theorem ec82752_2503_1_436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec82752_2503_1_78 (ec82752_2503_1_399 P) ec82752_2503_1_78 (ec82752_2503_1_399 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4531024) ec82752_2503_1_78 (ec82752_2503_1_399 P)

theorem ec82752_2503_1_437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec82752_2503_1_78 (ec82752_2503_1_399 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec82752_2503_1_78 (ec82752_2503_1_399 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_78 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4531024) ec82752_2503_1_78 (ec82752_2503_1_399 P)

@[reducible] noncomputable def ec82752_2503_1_440 :
    Nat :=
  Nat.add ec82752_2503_1_335 ec82752_2503_1_261

@[reducible] noncomputable def ec82752_2503_1_443 :
    Nat :=
  ec82752_2503_1_21 ec82752_2503_1_428

@[reducible] noncomputable def ec82752_2503_1_446 :
    Nat :=
  Nat.add ec82752_2503_1_330 ec82752_2503_1_281

@[reducible] noncomputable def ec82752_2503_1_447 :
    Nat :=
  Nat.add ec82752_2503_1_302 ec82752_2503_1_316

@[reducible] noncomputable def ec82752_2503_1_449 :
    Nat :=
  Nat.add ec82752_2503_1_329 ec82752_2503_1_299

theorem ec82752_2503_1_453 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 ec82752_2503_1_406 ec82752_2503_1_82 ec82752_2503_1_406 :=
  ec82752_2503_1_130 ec82752_2503_1_406

@[reducible] noncomputable def ec82752_2503_1_454 :
    Nat :=
  ec82752_2503_1_21 ec82752_2503_1_447

theorem ec82752_2503_1_461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (ec82752_2503_1_293 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec82752_2503_1_293 P)).1 (ec82752_2503_1_15 P).2

@[reducible] noncomputable def ec82752_2503_1_467 :
    Nat :=
  Nat.add ec82752_2503_1_284 ec82752_2503_1_363

@[reducible] noncomputable def ec82752_2503_1_469 :
    Nat :=
  Nat.add ec82752_2503_1_338 ec82752_2503_1_349

@[reducible] noncomputable def ec82752_2503_1_470 :
    Nat :=
  Nat.add ec82752_2503_1_351 ec82752_2503_1_323

@[reducible] noncomputable def ec82752_2503_1_471 :
    Nat :=
  Nat.add ec82752_2503_1_327 ec82752_2503_1_360

@[reducible] noncomputable def ec82752_2503_1_472 :
    Nat :=
  Nat.add ec82752_2503_1_357 ec82752_2503_1_346

theorem ec82752_2503_1_476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_2503_1_127 (ec82752_2503_1_473 P) ec82752_2503_1_127 (ec82752_2503_1_473 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10725960) ec82752_2503_1_127 (ec82752_2503_1_473 P)

theorem ec82752_2503_1_477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_2503_1_127 (ec82752_2503_1_473 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec82752_2503_1_127 (ec82752_2503_1_473 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_127 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10725960) ec82752_2503_1_127 (ec82752_2503_1_473 P)

theorem ec82752_2503_1_478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_2503_1_127 (ec82752_2503_1_473 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec82752_2503_1_127 (ec82752_2503_1_473 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_127 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10725960) ec82752_2503_1_127 (ec82752_2503_1_473 P)

theorem ec82752_2503_1_479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_2503_1_127 (ec82752_2503_1_473 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_2503_1_127 (ec82752_2503_1_473 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10725960) ec82752_2503_1_127 (ec82752_2503_1_473 P)

theorem ec82752_2503_1_481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_480 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_480 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec82752_2503_1_480 P)

theorem ec82752_2503_1_482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_480 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_480 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec82752_2503_1_480 P)

theorem ec82752_2503_1_483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_480 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_480 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_480 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec82752_2503_1_480 P)

theorem ec82752_2503_1_484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_480 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_480 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_480 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec82752_2503_1_480 P)

theorem ec82752_2503_1_485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_480 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_480 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec82752_2503_1_480 P)

@[reducible] noncomputable def ec82752_2503_1_486 :
    Nat :=
  Nat.add ec82752_2503_1_470 ec82752_2503_1_303

@[reducible] noncomputable def ec82752_2503_1_487 :
    Nat :=
  Nat.add ec82752_2503_1_324 ec82752_2503_1_469

@[reducible] noncomputable def ec82752_2503_1_490 :
    Nat :=
  Nat.add ec82752_2503_1_421 ec82752_2503_1_446

@[reducible] noncomputable def ec82752_2503_1_491 :
    Nat :=
  Nat.add ec82752_2503_1_472 ec82752_2503_1_350

@[reducible] noncomputable def ec82752_2503_1_495 :
    Nat :=
  Nat.add ec82752_2503_1_440 ec82752_2503_1_467

theorem ec82752_2503_1_496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_320 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec82752_2503_1_342 P).1 (ec82752_2503_1_317 P).1 (ec82752_2503_1_461 P)

theorem ec82752_2503_1_497 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec82752_2503_1_53 ec82752_2503_1_362 ec82752_2503_1_6 ec82752_2503_1_166 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec82752_2503_1_53 ec82752_2503_1_362 ec82752_2503_1_6 ec82752_2503_1_272 ec82752_2503_1_166 ec82752_2503_1_391

@[reducible] noncomputable def ec82752_2503_1_504 :
    Nat :=
  Nat.add ec82752_2503_1_491 ec82752_2503_1_443

@[reducible] noncomputable def ec82752_2503_1_508 :
    Nat :=
  Nat.add ec82752_2503_1_454 ec82752_2503_1_495

theorem ec82752_2503_1_515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_2503_1_127 (ec82752_2503_1_473 P) ec82752_2503_1_83 ec82752_2503_1_402 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_479 P ec82752_2503_1_83 (ec82752_2503_1_257 P) ec82752_2503_1_402 (ec82752_2503_1_476 P)

@[reducible] noncomputable def ec82752_2503_1_517 :
    Nat :=
  Nat.add ec82752_2503_1_487 ec82752_2503_1_504

@[reducible] noncomputable def ec82752_2503_1_519 :
    Nat :=
  Nat.add ec82752_2503_1_486 ec82752_2503_1_508

theorem ec82752_2503_1_524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163268) ec82752_2503_1_249 (ec82752_2503_1_522 P) ec82752_2503_1_249 (ec82752_2503_1_522 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1844674407370955163268) ec82752_2503_1_249 (ec82752_2503_1_522 P)

theorem ec82752_2503_1_525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955163268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163268) ec82752_2503_1_249 (ec82752_2503_1_522 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955163268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955163268) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1844674407370955163268) ec82752_2503_1_249 (ec82752_2503_1_522 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_249 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1844674407370955163268) ec82752_2503_1_249 (ec82752_2503_1_522 P)

theorem ec82752_2503_1_527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955163268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163268) ec82752_2503_1_249 (ec82752_2503_1_522 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955163268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955163268) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163268) ec82752_2503_1_249 (ec82752_2503_1_522 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1844674407370955163268) ec82752_2503_1_249 (ec82752_2503_1_522 P)

theorem ec82752_2503_1_528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955163268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163268) ec82752_2503_1_249 (ec82752_2503_1_522 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955163268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955163268) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1844674407370955163268) ec82752_2503_1_249 (ec82752_2503_1_522 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_249 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1844674407370955163268) ec82752_2503_1_249 (ec82752_2503_1_522 P)

theorem ec82752_2503_1_529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec82752_2503_1_526 P)

theorem ec82752_2503_1_530 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_526 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_526 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec82752_2503_1_526 P)

theorem ec82752_2503_1_531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_526 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_526 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec82752_2503_1_526 P)

theorem ec82752_2503_1_532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_526 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_526 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec82752_2503_1_526 P)

theorem ec82752_2503_1_533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec82752_2503_1_526 P)

theorem ec82752_2503_1_534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_526 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_526 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec82752_2503_1_526 P)

theorem ec82752_2503_1_535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_526 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_526 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec82752_2503_1_526 P)

@[reducible] noncomputable def ec82752_2503_1_536 :
    Nat :=
  Nat.add ec82752_2503_1_490 ec82752_2503_1_517

theorem ec82752_2503_1_537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_2503_1_127 (ec82752_2503_1_473 P) ec82752_2503_1_39 ec82752_2503_1_269 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_479 P ec82752_2503_1_39 ec82752_2503_1_252 ec82752_2503_1_269 (ec82752_2503_1_515 P)

theorem ec82752_2503_1_538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec82752_2503_1_127 (ec82752_2503_1_473 P) ec82752_2503_1_12 ec82752_2503_1_150 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_479 P ec82752_2503_1_12 ec82752_2503_1_98 ec82752_2503_1_150 (ec82752_2503_1_537 P)

theorem ec82752_2503_1_539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec82752_2503_1_127 (ec82752_2503_1_473 P)) ec82752_2503_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_127 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_478 P (nat_lit 1) ec82752_2503_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec82752_2503_1_538 P)

theorem ec82752_2503_1_540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163268) ec82752_2503_1_249 (ec82752_2503_1_522 P) ec82752_2503_1_239 (ec82752_2503_1_521 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_527 P ec82752_2503_1_239 (ec82752_2503_1_332 P) (ec82752_2503_1_521 P) (ec82752_2503_1_524 P)

theorem ec82752_2503_1_541 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_2503_1_272 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec82752_2503_1_53 ec82752_2503_1_362 (Nat.add ec82752_2503_1_176 ec82752_2503_1_242) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_2503_1_272 (nat_lit 0) (ec82752_2503_1_64 ec82752_2503_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec82752_2503_1_390) (ec82752_2503_1_394 ec82752_2503_1_6 ec82752_2503_1_272 ec82752_2503_1_166 ec82752_2503_1_391) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec82752_2503_1_390 ec82752_2503_1_176 ec82752_2503_1_242 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec82752_2503_1_390 ec82752_2503_1_132 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec82752_2503_1_390 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_2503_1_62 (nat_lit 0) ec82752_2503_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec82752_2503_1_390) (ec82752_2503_1_392 (nat_lit 1) ec82752_2503_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec82752_2503_1_497) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec82752_2503_1_390 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec82752_2503_1_62) ec82752_2503_1_272 ec82752_2503_1_113 ec82752_2503_1_135 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec82752_2503_1_390 ec82752_2503_1_62 ec82752_2503_1_71 (nat_lit 1000000) (ec82752_2503_1_394 (nat_lit 1) ec82752_2503_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec82752_2503_1_497)) (ec82752_2503_1_392 ec82752_2503_1_6 ec82752_2503_1_272 ec82752_2503_1_166 ec82752_2503_1_391) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec82752_2503_1_272 ec82752_2503_1_62 Bool.false (nat_lit 1000000) (nat_lit 0) ec82752_2503_1_266)))

theorem ec82752_2503_1_542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec82752_2503_1_42 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_2503_1_272 (ec82752_2503_1_42 P) ec82752_2503_1_541 (ec82752_2503_1_290 P)

theorem ec82752_2503_1_543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163268) ec82752_2503_1_249 (ec82752_2503_1_522 P) ec82752_2503_1_235 (ec82752_2503_1_514 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_527 P ec82752_2503_1_235 (ec82752_2503_1_372 P) (ec82752_2503_1_514 P) (ec82752_2503_1_540 P)

theorem ec82752_2503_1_544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163268) ec82752_2503_1_249 (ec82752_2503_1_522 P) ec82752_2503_1_216 (ec82752_2503_1_509 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_527 P ec82752_2503_1_216 (ec82752_2503_1_35 P) (ec82752_2503_1_509 P) (ec82752_2503_1_543 P)

theorem ec82752_2503_1_545 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163268) ec82752_2503_1_249 (ec82752_2503_1_522 P) ec82752_2503_1_189 (ec82752_2503_1_505 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_527 P ec82752_2503_1_189 (ec82752_2503_1_334 P) (ec82752_2503_1_505 P) (ec82752_2503_1_544 P)

theorem ec82752_2503_1_546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163268) ec82752_2503_1_249 (ec82752_2503_1_522 P) ec82752_2503_1_170 (ec82752_2503_1_494 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_527 P ec82752_2503_1_170 (ec82752_2503_1_371 P) (ec82752_2503_1_494 P) (ec82752_2503_1_545 P)

theorem ec82752_2503_1_547 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1844674407370955163268) ec82752_2503_1_249 (ec82752_2503_1_522 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_249 ec82752_2503_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_528 P ec82752_2503_1_118 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec82752_2503_1_489 P) (ec82752_2503_1_546 P)

theorem ec82752_2503_1_548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163268) ec82752_2503_1_249 (ec82752_2503_1_522 P) ec82752_2503_1_118 (ec82752_2503_1_489 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_527 P ec82752_2503_1_118 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec82752_2503_1_489 P) (ec82752_2503_1_546 P)

theorem ec82752_2503_1_549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163268) ec82752_2503_1_249 (ec82752_2503_1_522 P) ec82752_2503_1_88 (ec82752_2503_1_474 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_527 P ec82752_2503_1_88 (ec82752_2503_1_247 P) (ec82752_2503_1_474 P) (ec82752_2503_1_548 P)

theorem ec82752_2503_1_550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163268) ec82752_2503_1_249 (ec82752_2503_1_522 P) ec82752_2503_1_56 (ec82752_2503_1_389 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_527 P ec82752_2503_1_56 (ec82752_2503_1_310 P) (ec82752_2503_1_389 P) (ec82752_2503_1_549 P)

theorem ec82752_2503_1_551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163268) ec82752_2503_1_249 (ec82752_2503_1_522 P) ec82752_2503_1_4 (ec82752_2503_1_343 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_527 P ec82752_2503_1_4 ec82752_2503_1_62 (ec82752_2503_1_343 P) (ec82752_2503_1_550 P)

theorem ec82752_2503_1_553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) ec82752_2503_1_467 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add ec82752_2503_1_440 ec82752_2503_1_467) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_529 P ec82752_2503_1_440 ec82752_2503_1_467 Bool.false Bool.false (ec82752_2503_1_530 P (ec82752_2503_1_334 P) (ec82752_2503_1_313 P) ec82752_2503_1_335 ec82752_2503_1_261 (ec82752_2503_1_525 P ec82752_2503_1_189 (ec82752_2503_1_334 P) (ec82752_2503_1_505 P) (ec82752_2503_1_544 P)) (ec82752_2503_1_528 P (nat_lit 1) (ec82752_2503_1_313 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1844674407370955163268)) (ec82752_2503_1_551 P)) (ec82752_2503_1_321 P).2)

theorem ec82752_2503_1_554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec82752_2503_1_371 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_2503_1_334 P) (ec82752_2503_1_35 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add ec82752_2503_1_324 ec82752_2503_1_469) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_530 P (ec82752_2503_1_371 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_2503_1_334 P) (ec82752_2503_1_35 P)) ec82752_2503_1_324 ec82752_2503_1_469 (ec82752_2503_1_525 P ec82752_2503_1_170 (ec82752_2503_1_371 P) (ec82752_2503_1_494 P) (ec82752_2503_1_545 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec82752_2503_1_526 P) (ec82752_2503_1_334 P) (ec82752_2503_1_35 P) ec82752_2503_1_338 ec82752_2503_1_349 (ec82752_2503_1_528 P ec82752_2503_1_189 (ec82752_2503_1_334 P) (ec82752_2503_1_505 P) (ec82752_2503_1_544 P)) (ec82752_2503_1_528 P ec82752_2503_1_216 (ec82752_2503_1_35 P) (ec82752_2503_1_509 P) (ec82752_2503_1_543 P)))

theorem ec82752_2503_1_555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) ec82752_2503_1_495 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add ec82752_2503_1_454 ec82752_2503_1_495) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_529 P ec82752_2503_1_454 ec82752_2503_1_495 Bool.false Bool.false (ec82752_2503_1_533 P ec82752_2503_1_447 Bool.false (nat_lit 24) (ec82752_2503_1_535 P (ec82752_2503_1_247 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_2503_1_302 ec82752_2503_1_316 (ec82752_2503_1_525 P ec82752_2503_1_88 (ec82752_2503_1_247 P) (ec82752_2503_1_474 P) (ec82752_2503_1_548 P)) (ec82752_2503_1_547 P) (ec82752_2503_1_15 P).1))

theorem ec82752_2503_1_556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add ec82752_2503_1_324 ec82752_2503_1_469) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_554 P ((ec82752_2503_1_341 P).2.2.2.2.2.2.2.2.2.2.1 ((ec82752_2503_1_341 P).1 (ec82752_2503_1_321 P).1 (ec82752_2503_1_461 P)))

theorem ec82752_2503_1_557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec82752_2503_1_310 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec82752_2503_1_32 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add ec82752_2503_1_330 ec82752_2503_1_281) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_531 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec82752_2503_1_32 P)) (ec82752_2503_1_310 P) ec82752_2503_1_330 ec82752_2503_1_281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec82752_2503_1_526 P) (ec82752_2503_1_32 P) ec82752_2503_1_330 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec82752_2503_1_526 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_2503_1_316 (nat_lit 360) (ec82752_2503_1_547 P))) (ec82752_2503_1_528 P ec82752_2503_1_56 (ec82752_2503_1_310 P) (ec82752_2503_1_389 P) (ec82752_2503_1_549 P))

theorem ec82752_2503_1_558 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add ec82752_2503_1_330 ec82752_2503_1_281) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_557 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec82752_2503_1_310 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 360) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec82752_2503_1_260 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 360) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec82752_2503_1_238 Bool.false (nat_lit 360) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 360)))))

theorem ec82752_2503_1_560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec82752_2503_1_313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 385) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add ec82752_2503_1_264 ec82752_2503_1_326) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_530 P (ec82752_2503_1_313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 385) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec82752_2503_1_264 ec82752_2503_1_326 (ec82752_2503_1_525 P (nat_lit 1) (ec82752_2503_1_313 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1844674407370955163268)) (ec82752_2503_1_551 P)) (ec82752_2503_1_534 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec82752_2503_1_312 (nat_lit 385) (ec82752_2503_1_525 P ec82752_2503_1_118 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec82752_2503_1_489 P) (ec82752_2503_1_546 P)))

theorem ec82752_2503_1_561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_2503_1_89 (ec82752_2503_1_247 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add ec82752_2503_1_286 ec82752_2503_1_300) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_532 P ec82752_2503_1_89 (ec82752_2503_1_247 P) ec82752_2503_1_286 ec82752_2503_1_300 (ec82752_2503_1_534 P ec82752_2503_1_62 ec82752_2503_1_270 (nat_lit 18446744073709551616) (ec82752_2503_1_525 P ec82752_2503_1_4 ec82752_2503_1_62 (ec82752_2503_1_343 P) (ec82752_2503_1_550 P))) (ec82752_2503_1_528 P ec82752_2503_1_88 (ec82752_2503_1_247 P) (ec82752_2503_1_474 P) (ec82752_2503_1_548 P))

theorem ec82752_2503_1_562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) ec82752_2503_1_504 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add ec82752_2503_1_487 ec82752_2503_1_504) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_529 P ec82752_2503_1_487 ec82752_2503_1_504 Bool.false Bool.true (ec82752_2503_1_556 P)

theorem ec82752_2503_1_563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add ec82752_2503_1_264 ec82752_2503_1_326) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_560 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec82752_2503_1_313 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 385) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec82752_2503_1_259 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 385) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec82752_2503_1_240 Bool.false (nat_lit 385) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 385)))))

theorem ec82752_2503_1_564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) ec82752_2503_1_446 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add ec82752_2503_1_421 ec82752_2503_1_446) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_529 P ec82752_2503_1_421 ec82752_2503_1_446 Bool.false Bool.false (ec82752_2503_1_563 P)

theorem ec82752_2503_1_572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add ec82752_2503_1_440 ec82752_2503_1_467) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_553 P (ec82752_2503_1_531 P (ec82752_2503_1_310 P) (ec82752_2503_1_332 P) ec82752_2503_1_284 ec82752_2503_1_363 (ec82752_2503_1_525 P ec82752_2503_1_56 (ec82752_2503_1_310 P) (ec82752_2503_1_389 P) (ec82752_2503_1_549 P)) (ec82752_2503_1_528 P ec82752_2503_1_239 (ec82752_2503_1_332 P) (ec82752_2503_1_521 P) (ec82752_2503_1_524 P)) (ec82752_2503_1_317 P).2)

theorem ec82752_2503_1_581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add ec82752_2503_1_421 ec82752_2503_1_446) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_564 P (ec82752_2503_1_558 P)

theorem ec82752_2503_1_583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) ec82752_2503_1_517 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add ec82752_2503_1_490 ec82752_2503_1_517) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_529 P ec82752_2503_1_490 ec82752_2503_1_517 Bool.false Bool.true (ec82752_2503_1_581 P)

theorem ec82752_2503_1_589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add ec82752_2503_1_454 ec82752_2503_1_495) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_555 P (ec82752_2503_1_572 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end


