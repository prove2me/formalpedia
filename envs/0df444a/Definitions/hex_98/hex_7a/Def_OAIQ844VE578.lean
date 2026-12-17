-- Prove2me | Definitions.hex_98.hex_7a.Def_OAIQ844VE578
-- name    : OAIQ844VE578
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T07:45:40.912926+00:00
-- url     : https://prove2.me/theorems/987a7f41-7003-5049-9907-42b114eede2a
-- title:
--   Definitions bundle OAIQ844VE578 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 480 declarations of OpenAI's Lean: 136 definitions and 344 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_1016`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_1032`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_1057`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_1079`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_937`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_938`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_988`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_992`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_468`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_477`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_493`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_498`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_513`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_517`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_518`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_530`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_532`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_543`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_547`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_548`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_550`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_552`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_565`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_566`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_572`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_575`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_577`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_595`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_599`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_631`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_632`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_642`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_644`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_652`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_655`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_759`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_763`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_764`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_765`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6950_1_768` and 96 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CongruenceCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruenceCorrection.lean), [`EffectiveVojta_Obstruction_TranslationPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TranslationPath.lean), [`EffectiveVojta_Obstruction_TransportSchedule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportSchedule.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE568`, `OAIQ844VE569`, `OAIQ844VE571`, `OAIQ844VE572`, `OAIQ844VE573`, `OAIQ844VE574` and `OAIQ844VE575` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE584` and `OAIQ844VE585`.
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
import Definitions.hex_94.hex_76.Def_OAIQ844VE568
import Definitions.hex_ee.hex_53.Def_OAIQ844VE569
import Definitions.hex_23.hex_8e.Def_OAIQ844VE571
import Definitions.hex_7f.hex_84.Def_OAIQ844VE572
import Definitions.hex_42.hex_0b.Def_OAIQ844VE573
import Definitions.hex_82.hex_54.Def_OAIQ844VE574
import Definitions.hex_a1.hex_73.Def_OAIQ844VE575

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruenceCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

@[reducible] noncomputable def ec47247_6950_1_468 :
    Nat :=
  ec47247_6950_1_466 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_477 :
    Nat :=
  ec47247_6950_1_464 (nat_lit 1)

@[reducible] noncomputable def ec47247_6950_1_493 :
    Nat :=
  ec47247_6950_1_466 ec47247_6950_1_38

@[reducible] noncomputable def ec47247_6950_1_498 :
    Nat :=
  ec47247_6950_1_464 ec47247_6950_1_38

@[reducible] noncomputable def ec47247_6950_1_513 :
    Nat :=
  Nat.mul (nat_lit 69) ec47247_6950_1_498

@[reducible] noncomputable def ec47247_6950_1_517 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6950_1_493

@[reducible] noncomputable def ec47247_6950_1_518 :
    Nat :=
  ec47247_6950_1_464 ec47247_6950_1_68

@[reducible] noncomputable def ec47247_6950_1_530 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_6950_1_518

@[reducible] noncomputable def ec47247_6950_1_532 :
    Nat :=
  ec47247_6950_1_464 ec47247_6950_1_119

@[reducible] noncomputable def ec47247_6950_1_543 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3072500)) ec47247_6950_1_517

@[reducible] noncomputable def ec47247_6950_1_547 :
    Nat :=
  ec47247_6950_1_466 ec47247_6950_1_191

@[reducible] noncomputable def ec47247_6950_1_548 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_6950_1_528

@[reducible] noncomputable def ec47247_6950_1_550 :
    Nat :=
  ec47247_6950_1_464 ec47247_6950_1_191

@[reducible] noncomputable def ec47247_6950_1_552 :
    Nat :=
  Nat.mul (nat_lit 594) ec47247_6950_1_532

@[reducible] noncomputable def ec47247_6950_1_565 :
    Nat :=
  ec47247_6950_1_466 ec47247_6950_1_241

@[reducible] noncomputable def ec47247_6950_1_566 :
    Nat :=
  ec47247_6950_1_464 ec47247_6950_1_241

@[reducible] noncomputable def ec47247_6950_1_572 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_6950_1_565

@[reducible] noncomputable def ec47247_6950_1_575 :
    Nat :=
  ec47247_6950_1_464 ec47247_6950_1_299

@[reducible] noncomputable def ec47247_6950_1_577 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_6950_1_566

@[reducible] noncomputable def ec47247_6950_1_595 :
    Nat :=
  ec47247_6950_1_466 ec47247_6950_1_343

@[reducible] noncomputable def ec47247_6950_1_599 :
    Nat :=
  ec47247_6950_1_466 ec47247_6950_1_371

@[reducible] noncomputable def ec47247_6950_1_631 :
    Nat :=
  ec47247_6950_1_466 ec47247_6950_1_410

@[reducible] noncomputable def ec47247_6950_1_632 :
    Nat :=
  ec47247_6950_1_464 ec47247_6950_1_410

@[reducible] noncomputable def ec47247_6950_1_642 :
    Nat :=
  ec47247_6950_1_466 ec47247_6950_1_423

@[reducible] noncomputable def ec47247_6950_1_644 :
    Nat :=
  ec47247_6950_1_464 ec47247_6950_1_423

@[reducible] noncomputable def ec47247_6950_1_652 :
    Nat :=
  Nat.mul (nat_lit 300) ec47247_6950_1_644

@[reducible] noncomputable def ec47247_6950_1_655 :
    Nat :=
  Nat.mul (nat_lit 230) ec47247_6950_1_642

@[reducible] noncomputable def ec47247_6950_1_759 :
    Nat :=
  Nat.add ec47247_6950_1_513 ec47247_6950_1_548

@[reducible] noncomputable def ec47247_6950_1_763 :
    Nat :=
  Nat.add ec47247_6950_1_530 ec47247_6950_1_550

@[reducible] noncomputable def ec47247_6950_1_764 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 44528)) ec47247_6950_1_759

@[reducible] noncomputable def ec47247_6950_1_765 :
    Nat :=
  Nat.add ec47247_6950_1_477 ec47247_6950_1_599

@[reducible] noncomputable def ec47247_6950_1_768 :
    Nat :=
  ec47247_6950_1_24 ec47247_6950_1_765

@[reducible] noncomputable def ec47247_6950_1_769 :
    Nat :=
  Nat.add ec47247_6950_1_552 ec47247_6950_1_572

@[reducible] noncomputable def ec47247_6950_1_770 :
    Nat :=
  Nat.add ec47247_6950_1_577 ec47247_6950_1_547

@[reducible] noncomputable def ec47247_6950_1_774 :
    Nat :=
  ec47247_6950_1_24 ec47247_6950_1_770

@[reducible] noncomputable def ec47247_6950_1_775 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5249)) ec47247_6950_1_769

@[reducible] noncomputable def ec47247_6950_1_780 :
    Nat :=
  Nat.add ec47247_6950_1_632 ec47247_6950_1_595

@[reducible] noncomputable def ec47247_6950_1_788 :
    Nat :=
  Nat.add ec47247_6950_1_575 ec47247_6950_1_655

@[reducible] noncomputable def ec47247_6950_1_793 :
    Nat :=
  ec47247_6950_1_13 ec47247_6950_1_780

@[reducible] noncomputable def ec47247_6950_1_796 :
    Nat :=
  ec47247_6950_1_13 ec47247_6950_1_788

@[reducible] noncomputable def ec47247_6950_1_799 :
    Nat :=
  Nat.add ec47247_6950_1_763 ec47247_6950_1_468

@[reducible] noncomputable def ec47247_6950_1_804 :
    Nat :=
  Nat.add ec47247_6950_1_652 ec47247_6950_1_631

@[reducible] noncomputable def ec47247_6950_1_805 :
    Nat :=
  ec47247_6950_1_24 ec47247_6950_1_799

@[reducible] noncomputable def ec47247_6950_1_810 :
    Nat :=
  ec47247_6950_1_13 ec47247_6950_1_804

@[reducible] noncomputable def ec47247_6950_1_845 :
    Nat :=
  Nat.add ec47247_6950_1_543 ec47247_6950_1_810

@[reducible] noncomputable def ec47247_6950_1_848 :
    Nat :=
  Nat.add ec47247_6950_1_774 ec47247_6950_1_775

@[reducible] noncomputable def ec47247_6950_1_861 :
    Nat :=
  Nat.add ec47247_6950_1_768 ec47247_6950_1_805

@[reducible] noncomputable def ec47247_6950_1_872 :
    Nat :=
  Nat.add ec47247_6950_1_764 ec47247_6950_1_845

theorem ec47247_6950_1_873 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_448 P) (Nat.add ec47247_6950_1_120 ec47247_6950_1_220) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_6950_1_448 P) (ec47247_6950_1_63 P) (ec47247_6950_1_6 P) ec47247_6950_1_120 ec47247_6950_1_220 (ec47247_6950_1_445 P (nat_lit 1) (ec47247_6950_1_63 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec47247_6950_1_745 P)) (ec47247_6950_1_445 P ec47247_6950_1_15 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6950_1_226 P) (ec47247_6950_1_446 P)) (ec47247_6950_1_29 P)

@[reducible] noncomputable def ec47247_6950_1_902 :
    Nat :=
  Nat.add ec47247_6950_1_796 ec47247_6950_1_861

theorem ec47247_6950_1_935 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_924 P) ec47247_6950_1_414 ec47247_6950_1_528 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_924 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec47247_6950_1_414) (Nat.mul n ec47247_6950_1_528) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_931 P ec47247_6950_1_414 ec47247_6950_1_528

@[reducible] noncomputable def ec47247_6950_1_939 :
    Nat :=
  Nat.add ec47247_6950_1_872 ec47247_6950_1_902

theorem ec47247_6950_1_957 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6950_1_404 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec47247_6950_1_404 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6950_1_40 P) (ec47247_6950_1_956 P)

theorem ec47247_6950_1_958 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6950_1_404 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6950_1_956 P) (ec47247_6950_1_40 P)

theorem ec47247_6950_1_984 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) ec47247_6950_1_775 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) (Nat.add ec47247_6950_1_774 ec47247_6950_1_775) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_930 P ec47247_6950_1_774 ec47247_6950_1_775 Bool.false Bool.false (ec47247_6950_1_927 P ec47247_6950_1_770 Bool.false (nat_lit 223999) (ec47247_6950_1_929 P ec47247_6950_1_88 ec47247_6950_1_41 ec47247_6950_1_577 ec47247_6950_1_547 (ec47247_6950_1_932 P ec47247_6950_1_47 ec47247_6950_1_566 (nat_lit 6) (ec47247_6950_1_925 P ec47247_6950_1_241 ec47247_6950_1_47 ec47247_6950_1_773 (ec47247_6950_1_975 P))) (ec47247_6950_1_923 P ec47247_6950_1_191 ec47247_6950_1_41 ec47247_6950_1_736 (ec47247_6950_1_977 P)) ec47247_6950_1_166))

theorem ec47247_6950_1_985 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_924 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec47247_6950_1_104 ec47247_6950_1_41)) (Nat.add ec47247_6950_1_530 ec47247_6950_1_550) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_6950_1_924 P) ec47247_6950_1_104 ec47247_6950_1_41 ec47247_6950_1_530 ec47247_6950_1_550 (ec47247_6950_1_932 P ec47247_6950_1_45 ec47247_6950_1_518 (nat_lit 6) (ec47247_6950_1_925 P ec47247_6950_1_68 ec47247_6950_1_45 ec47247_6950_1_405 (ec47247_6950_1_980 P))) (ec47247_6950_1_925 P ec47247_6950_1_191 ec47247_6950_1_41 ec47247_6950_1_736 (ec47247_6950_1_977 P))

theorem ec47247_6950_1_988 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) (Nat.mul (Nat.succ (nat_lit 5249)) ec47247_6950_1_769) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_927 P ec47247_6950_1_769 Bool.false (nat_lit 5249) (ec47247_6950_1_928 P ec47247_6950_1_429 ec47247_6950_1_83 ec47247_6950_1_552 ec47247_6950_1_572 (ec47247_6950_1_932 P ec47247_6950_1_414 ec47247_6950_1_532 (nat_lit 594) (ec47247_6950_1_981 P)) (ec47247_6950_1_931 P ec47247_6950_1_47 ec47247_6950_1_565 (nat_lit 256) (ec47247_6950_1_923 P ec47247_6950_1_241 ec47247_6950_1_47 ec47247_6950_1_773 (ec47247_6950_1_975 P))) ec47247_6950_1_297)

theorem ec47247_6950_1_990 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6950_1_924 P) ec47247_6950_1_48 ec47247_6950_1_468 → @Eq.{1} Real ec47247_6950_1_48 ec47247_6950_1_239 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) (Nat.add ec47247_6950_1_763 ec47247_6950_1_468) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_929 P ec47247_6950_1_239 ec47247_6950_1_48 ec47247_6950_1_763 ec47247_6950_1_468 (ec47247_6950_1_985 P)

theorem ec47247_6950_1_991 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) (Nat.add ec47247_6950_1_543 ec47247_6950_1_810) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_930 P ec47247_6950_1_543 ec47247_6950_1_810 Bool.true Bool.false (ec47247_6950_1_927 P ec47247_6950_1_517 Bool.true (nat_lit 3072500) (ec47247_6950_1_933 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6950_1_102 (nat_lit 0) ec47247_6950_1_493 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6950_1_924 P)) (ec47247_6950_1_923 P ec47247_6950_1_38 ec47247_6950_1_102 ec47247_6950_1_201 (ec47247_6950_1_982 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec47247_6950_1_927 P ec47247_6950_1_804 Bool.false (nat_lit 3199) (ec47247_6950_1_929 P (ec47247_6950_1_130 P) (ec47247_6950_1_417 P) ec47247_6950_1_652 ec47247_6950_1_631 (ec47247_6950_1_932 P (ec47247_6950_1_75 P) ec47247_6950_1_644 (nat_lit 300) (ec47247_6950_1_925 P ec47247_6950_1_423 (ec47247_6950_1_75 P) (ec47247_6950_1_901 P) (ec47247_6950_1_922 P))) (ec47247_6950_1_923 P ec47247_6950_1_410 (ec47247_6950_1_417 P) (ec47247_6950_1_876 P) (ec47247_6950_1_948 P)) (ec47247_6950_1_338 P)))

theorem ec47247_6950_1_993 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_886 P) (Nat.add ec47247_6950_1_687 ec47247_6950_1_682) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_894 P ec47247_6950_1_687 ec47247_6950_1_682 Bool.false Bool.false (ec47247_6950_1_892 P ec47247_6950_1_662 Bool.false (nat_lit 7) (ec47247_6950_1_896 P (ec47247_6950_1_560 P) (ec47247_6950_1_544 P) ec47247_6950_1_456 ec47247_6950_1_478 (ec47247_6950_1_889 P ec47247_6950_1_107 (ec47247_6950_1_560 P) (ec47247_6950_1_766 P) (ec47247_6950_1_964 P)) (ec47247_6950_1_888 P ec47247_6950_1_189 (ec47247_6950_1_544 P) (ec47247_6950_1_835 P) (ec47247_6950_1_961 P)) (ec47247_6950_1_546 P))) (ec47247_6950_1_892 P ec47247_6950_1_659 Bool.false (nat_lit 7) (ec47247_6950_1_895 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6950_1_406 P)) (ec47247_6950_1_425 P) ec47247_6950_1_494 ec47247_6950_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec47247_6950_1_886 P) (ec47247_6950_1_406 P) ec47247_6950_1_494 (ec47247_6950_1_888 P ec47247_6950_1_279 (ec47247_6950_1_406 P) (ec47247_6950_1_853 P) (ec47247_6950_1_951 P))) (ec47247_6950_1_888 P ec47247_6950_1_59 (ec47247_6950_1_425 P) (ec47247_6950_1_596 P) (ec47247_6950_1_966 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec47247_6950_1_406 P))))

theorem ec47247_6950_1_994 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_782 P) (Nat.add ec47247_6950_1_525 ec47247_6950_1_647) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_790 P ec47247_6950_1_525 ec47247_6950_1_647 Bool.true Bool.false (ec47247_6950_1_791 P ec47247_6950_1_492 Bool.true (nat_lit 63) (ec47247_6950_1_786 P ec47247_6950_1_173 ec47247_6950_1_90 ec47247_6950_1_331 ec47247_6950_1_359 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec47247_6950_1_782 P) ec47247_6950_1_149 ec47247_6950_1_331 (ec47247_6950_1_818 P (nat_lit 833) (ec47247_6950_1_942 P))) (ec47247_6950_1_789 P ec47247_6950_1_43 ec47247_6950_1_318 (nat_lit 512) (ec47247_6950_1_785 P ec47247_6950_1_27 ec47247_6950_1_43 ec47247_6950_1_278 (ec47247_6950_1_934 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 7428) ec47247_6950_1_123 ec47247_6950_1_514 (Nat.add ec47247_6950_1_474 ec47247_6950_1_484) ec47247_6950_1_173 ec47247_6950_1_90 (Nat.mul (nat_lit 833) ec47247_6950_1_203) (Nat.mul (nat_lit 512) ec47247_6950_1_251) (ec47247_6950_1_590 ec47247_6950_1_102 ec47247_6950_1_203 (nat_lit 833) (ec47247_6950_1_579 (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7428)) ec47247_6950_1_858)) (ec47247_6950_1_590 ec47247_6950_1_43 ec47247_6950_1_251 (nat_lit 512) (ec47247_6950_1_579 ec47247_6950_1_3 ec47247_6950_1_43 ec47247_6950_1_276 ec47247_6950_1_828)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_6950_1_578 ec47247_6950_1_474 ec47247_6950_1_484 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_6950_1_578 ec47247_6950_1_95 ec47247_6950_1_149 ec47247_6950_1_341 ec47247_6950_1_236 (ec47247_6950_1_590 ec47247_6950_1_47 ec47247_6950_1_308 (nat_lit 512) (ec47247_6950_1_579 ec47247_6950_1_60 ec47247_6950_1_47 ec47247_6950_1_402 ec47247_6950_1_583)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_6950_1_578 ec47247_6950_1_102 ec47247_6950_1_178 (nat_lit 833) (ec47247_6950_1_580 (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7428)) ec47247_6950_1_858)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 50700) ec47247_6950_1_118 ec47247_6950_1_640 (Nat.add ec47247_6950_1_485 ec47247_6950_1_524) ec47247_6950_1_95 ec47247_6950_1_149 (Nat.mul (nat_lit 512) ec47247_6950_1_303) (Nat.mul (nat_lit 833) ec47247_6950_1_182) (ec47247_6950_1_713 ec47247_6950_1_47 ec47247_6950_1_303 (nat_lit 512) (ec47247_6950_1_702 ec47247_6950_1_61 ec47247_6950_1_47 ec47247_6950_1_567 ec47247_6950_1_692)) (ec47247_6950_1_709 ec47247_6950_1_102 ec47247_6950_1_182 (nat_lit 833) (ec47247_6950_1_696 (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700)) ec47247_6950_1_885)) (nat_lit 4) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_6950_1_700 ec47247_6950_1_485 ec47247_6950_1_524 Bool.true Bool.false (ec47247_6950_1_723 ec47247_6950_1_449 Bool.true (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_6950_1_700 ec47247_6950_1_431 ec47247_6950_1_140 ec47247_6950_1_330 ec47247_6950_1_286 (ec47247_6950_1_709 ec47247_6950_1_414 ec47247_6950_1_259 (nat_lit 10) (ec47247_6950_1_696 ec47247_6950_1_14 ec47247_6950_1_414 ec47247_6950_1_247 ec47247_6950_1_852)) (ec47247_6950_1_713 ec47247_6950_1_102 ec47247_6950_1_200 (nat_lit 7) (ec47247_6950_1_702 (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700)) ec47247_6950_1_885)) ec47247_6950_1_950)) (ec47247_6950_1_723 ec47247_6950_1_491 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec47247_6950_1_700 ec47247_6950_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec47247_6950_1_414) ec47247_6950_1_352 ec47247_6950_1_314 (ec47247_6950_1_709 ec47247_6950_1_47 ec47247_6950_1_325 (nat_lit 256) (ec47247_6950_1_696 ec47247_6950_1_61 ec47247_6950_1_47 ec47247_6950_1_567 ec47247_6950_1_692)) (ec47247_6950_1_713 ec47247_6950_1_414 ec47247_6950_1_265 (nat_lit 595) (ec47247_6950_1_702 ec47247_6950_1_14 ec47247_6950_1_414 ec47247_6950_1_247 ec47247_6950_1_852)) ec47247_6950_1_294.2))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_6950_1_578 ec47247_6950_1_461 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec47247_6950_1_578 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6950_1_47) ec47247_6950_1_43 ec47247_6950_1_306 ec47247_6950_1_277 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec47247_6950_1_578 ec47247_6950_1_47 ec47247_6950_1_306 (ec47247_6950_1_580 ec47247_6950_1_60 ec47247_6950_1_47 ec47247_6950_1_402 ec47247_6950_1_583)) (ec47247_6950_1_580 ec47247_6950_1_3 ec47247_6950_1_43 ec47247_6950_1_276 ec47247_6950_1_828) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 5)))))))) (ec47247_6950_1_791 P ec47247_6950_1_630 Bool.false (nat_lit 32767) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6950_1_782 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6950_1_133 P) ec47247_6950_1_43) (ec47247_6950_1_559 P) ec47247_6950_1_496 ec47247_6950_1_380 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_6950_1_782 P) (ec47247_6950_1_133 P) ec47247_6950_1_43 ec47247_6950_1_344 ec47247_6950_1_312 (ec47247_6950_1_783 P ec47247_6950_1_62 (ec47247_6950_1_133 P) ec47247_6950_1_400 (ec47247_6950_1_897 P)) (ec47247_6950_1_783 P ec47247_6950_1_27 ec47247_6950_1_43 ec47247_6950_1_278 (ec47247_6950_1_934 P))) (ec47247_6950_1_785 P ec47247_6950_1_131 (ec47247_6950_1_559 P) (ec47247_6950_1_540 P) (ec47247_6950_1_784 P)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec47247_6950_1_544 P) (ec47247_6950_1_63 P) Bool.false (nat_lit 1) (nat_lit 5) (ec47247_6950_1_678 P) (@Eq.refl.{1} Bool Bool.true)).2 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8) ec47247_6950_1_67 (ec47247_6950_1_377 P) ec47247_6950_1_503 (ec47247_6950_1_63 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6950_1_111 (nat_lit 0) (ec47247_6950_1_797 P) (ec47247_6950_1_452 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec47247_6950_1_665 P Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6950_1_448 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (nat_lit 0) ec47247_6950_1_185 (ec47247_6950_1_452 P) (ec47247_6950_1_740 P) (ec47247_6950_1_958 P)) (ec47247_6950_1_873 P))))))

theorem ec47247_6950_1_998 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6950_1_160 ec47247_6950_1_427 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) (Nat.add ec47247_6950_1_513 ec47247_6950_1_548) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_933 P ec47247_6950_1_160 ec47247_6950_1_427 ec47247_6950_1_513 ec47247_6950_1_548 (ec47247_6950_1_932 P ec47247_6950_1_102 ec47247_6950_1_498 (nat_lit 69) (ec47247_6950_1_925 P ec47247_6950_1_38 ec47247_6950_1_102 ec47247_6950_1_201 (ec47247_6950_1_982 P))) (ec47247_6950_1_935 P (nat_lit 100) (ec47247_6950_1_979 P))

theorem ec47247_6950_1_999 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) (Nat.add ec47247_6950_1_513 ec47247_6950_1_548) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_998 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec47247_6950_1_1000 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) (Nat.mul (Nat.succ (nat_lit 44528)) ec47247_6950_1_759) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_927 P ec47247_6950_1_759 Bool.true (nat_lit 44528) (ec47247_6950_1_999 P)

theorem ec47247_6950_1_1003 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) ec47247_6950_1_845 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) (Nat.add ec47247_6950_1_764 ec47247_6950_1_845) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_930 P ec47247_6950_1_764 ec47247_6950_1_845 Bool.true Bool.true (ec47247_6950_1_1000 P)

theorem ec47247_6950_1_1014 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec47247_6950_1_48 ec47247_6950_1_239 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) (Nat.add ec47247_6950_1_763 ec47247_6950_1_468) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_990 P (ec47247_6950_1_923 P (nat_lit 1) ec47247_6950_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48354404)) (ec47247_6950_1_983 P))

theorem ec47247_6950_1_1015 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) (Nat.add ec47247_6950_1_763 ec47247_6950_1_468) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_1014 P ec47247_6950_1_292

theorem ec47247_6950_1_1017 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) (Nat.mul (Nat.succ (nat_lit 223999)) ec47247_6950_1_799) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_927 P ec47247_6950_1_799 Bool.false (nat_lit 223999) (ec47247_6950_1_1015 P)

theorem ec47247_6950_1_1022 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) (Nat.add ec47247_6950_1_774 ec47247_6950_1_775) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_984 P (ec47247_6950_1_988 P)

theorem ec47247_6950_1_1027 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_886 P) (Nat.add ec47247_6950_1_767 ec47247_6950_1_832) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_997 P (ec47247_6950_1_993 P)

theorem ec47247_6950_1_1030 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_886 P) ec47247_6950_1_879 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_886 P) (Nat.add ec47247_6950_1_866 ec47247_6950_1_879) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_894 P ec47247_6950_1_866 ec47247_6950_1_879 Bool.true Bool.true (ec47247_6950_1_1027 P)

theorem ec47247_6950_1_1031 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) (Nat.add ec47247_6950_1_764 ec47247_6950_1_845) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_1003 P (ec47247_6950_1_991 P)

theorem ec47247_6950_1_1034 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) ec47247_6950_1_902 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) (Nat.add ec47247_6950_1_872 ec47247_6950_1_902) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_930 P ec47247_6950_1_872 ec47247_6950_1_902 Bool.true Bool.false (ec47247_6950_1_1031 P)

theorem ec47247_6950_1_1037 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_717 P) (Nat.add ec47247_6950_1_470 ec47247_6950_1_489) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_1036 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6950_1_717 P) ec47247_6950_1_455 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6950_1_717 P) (ec47247_6950_1_417 P) (ec47247_6950_1_46 P) ec47247_6950_1_335 ec47247_6950_1_232 (ec47247_6950_1_724 P ec47247_6950_1_58 (ec47247_6950_1_417 P) (ec47247_6950_1_401 P) (ec47247_6950_1_721 P)) (ec47247_6950_1_715 P ec47247_6950_1_0 (ec47247_6950_1_46 P) ec47247_6950_1_271 (ec47247_6950_1_856 P)) (ec47247_6950_1_957 P)))

theorem ec47247_6950_1_1038 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) (Nat.add ec47247_6950_1_768 ec47247_6950_1_805) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_930 P ec47247_6950_1_768 ec47247_6950_1_805 Bool.false Bool.false (ec47247_6950_1_927 P ec47247_6950_1_765 Bool.false (nat_lit 223999) (ec47247_6950_1_929 P ec47247_6950_1_48 ec47247_6950_1_480 ec47247_6950_1_477 ec47247_6950_1_599 (ec47247_6950_1_925 P (nat_lit 1) ec47247_6950_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48354404)) (ec47247_6950_1_983 P)) (ec47247_6950_1_923 P ec47247_6950_1_371 ec47247_6950_1_480 (ec47247_6950_1_846 P) (ec47247_6950_1_965 P)) ec47247_6950_1_663)) (ec47247_6950_1_1017 P)

theorem ec47247_6950_1_1039 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6950_1_165 (ec47247_6950_1_86 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_172 (ec47247_6950_1_643 P) ec47247_6950_1_677 ec47247_6950_1_165 (ec47247_6950_1_86 P) ec47247_6950_1_260 ec47247_6950_1_310 (ec47247_6950_1_732 P ec47247_6950_1_102 ec47247_6950_1_219 (nat_lit 263925) (ec47247_6950_1_715 P (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212)) (ec47247_6950_1_883 P))) (ec47247_6950_1_725 P (ec47247_6950_1_46 P) ec47247_6950_1_242 (nat_lit 64) (ec47247_6950_1_724 P ec47247_6950_1_0 (ec47247_6950_1_46 P) ec47247_6950_1_271 (ec47247_6950_1_856 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec47247_6950_1_1037 P)

theorem ec47247_6950_1_1040 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_601 P) (Nat.add ec47247_6950_1_266 ec47247_6950_1_348) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6950_1_601 P) ec47247_6950_1_165 (ec47247_6950_1_86 P) ec47247_6950_1_266 ec47247_6950_1_348 (ec47247_6950_1_618 P ec47247_6950_1_102 ec47247_6950_1_197 (nat_lit 263925) (ec47247_6950_1_603 P (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212)) (ec47247_6950_1_864 P))) (ec47247_6950_1_619 P (ec47247_6950_1_46 P) ec47247_6950_1_320 (nat_lit 64) (ec47247_6950_1_604 P ec47247_6950_1_58 (ec47247_6950_1_46 P) (ec47247_6950_1_422 P) (ec47247_6950_1_605 P))) (ec47247_6950_1_1039 P)

theorem ec47247_6950_1_1041 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_601 P) ec47247_6950_1_489 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_601 P) (Nat.add ec47247_6950_1_470 ec47247_6950_1_489) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6950_1_601 P) ec47247_6950_1_470 ec47247_6950_1_489 Bool.true Bool.false (ec47247_6950_1_1040 P)

theorem ec47247_6950_1_1042 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_601 P) (Nat.add ec47247_6950_1_470 ec47247_6950_1_489) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_1041 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6950_1_601 P) ec47247_6950_1_455 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6950_1_601 P) (ec47247_6950_1_46 P) (ec47247_6950_1_133 P) ec47247_6950_1_335 ec47247_6950_1_232 (ec47247_6950_1_603 P ec47247_6950_1_58 (ec47247_6950_1_46 P) (ec47247_6950_1_422 P) (ec47247_6950_1_605 P)) (ec47247_6950_1_604 P ec47247_6950_1_0 (ec47247_6950_1_133 P) ec47247_6950_1_271 (ec47247_6950_1_838 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))))

theorem ec47247_6950_1_1043 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6950_1_165 (ec47247_6950_1_177 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_172 (ec47247_6950_1_545 P) ec47247_6950_1_677 ec47247_6950_1_165 (ec47247_6950_1_177 P) ec47247_6950_1_260 ec47247_6950_1_310 (ec47247_6950_1_619 P ec47247_6950_1_102 ec47247_6950_1_219 (nat_lit 263925) (ec47247_6950_1_604 P (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212)) (ec47247_6950_1_864 P))) (ec47247_6950_1_618 P (ec47247_6950_1_133 P) ec47247_6950_1_242 (nat_lit 64) (ec47247_6950_1_603 P ec47247_6950_1_0 (ec47247_6950_1_133 P) ec47247_6950_1_271 (ec47247_6950_1_838 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec47247_6950_1_1042 P)

theorem ec47247_6950_1_1044 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_782 P) (Nat.add ec47247_6950_1_302 ec47247_6950_1_367) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_786 P ec47247_6950_1_165 (ec47247_6950_1_177 P) ec47247_6950_1_302 ec47247_6950_1_367 (ec47247_6950_1_787 P ec47247_6950_1_102 ec47247_6950_1_246 (nat_lit 263925) (ec47247_6950_1_783 P (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 540911616)) (ec47247_6950_1_940 P))) (ec47247_6950_1_789 P (ec47247_6950_1_133 P) ec47247_6950_1_340 (nat_lit 64) (ec47247_6950_1_785 P ec47247_6950_1_62 (ec47247_6950_1_133 P) ec47247_6950_1_400 (ec47247_6950_1_897 P))) (ec47247_6950_1_1043 P)

theorem ec47247_6950_1_1045 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_782 P) (Nat.mul (Nat.succ (nat_lit 511)) ec47247_6950_1_521) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_791 P ec47247_6950_1_521 Bool.true (nat_lit 511) (ec47247_6950_1_1044 P)

theorem ec47247_6950_1_1046 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_782 P) ec47247_6950_1_777 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_782 P) (Nat.add ec47247_6950_1_542 ec47247_6950_1_777) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_790 P ec47247_6950_1_542 ec47247_6950_1_777 Bool.true Bool.true (ec47247_6950_1_1045 P)

theorem ec47247_6950_1_1049 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) (Nat.add ec47247_6950_1_796 ec47247_6950_1_861) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_930 P ec47247_6950_1_796 ec47247_6950_1_861 Bool.false Bool.false (ec47247_6950_1_927 P ec47247_6950_1_788 Bool.false (nat_lit 3199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_6950_1_924 P) (ec47247_6950_1_416 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 230) (ec47247_6950_1_75 P)) ec47247_6950_1_575 ec47247_6950_1_655 (ec47247_6950_1_925 P ec47247_6950_1_299 (ec47247_6950_1_416 P) ec47247_6950_1_795 (ec47247_6950_1_973 P)) (ec47247_6950_1_931 P (ec47247_6950_1_75 P) ec47247_6950_1_642 (nat_lit 230) (ec47247_6950_1_949 P)) (ec47247_6950_1_78 P ec47247_6950_1_51 (@Eq.refl.{1} Bool Bool.true)).2.2.1)) (ec47247_6950_1_1038 P)

theorem ec47247_6950_1_1050 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_782 P) (Nat.add ec47247_6950_1_542 ec47247_6950_1_777) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_1046 P (ec47247_6950_1_994 P)

theorem ec47247_6950_1_1051 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6950_1_139 (ec47247_6950_1_569 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 540911616) ec47247_6950_1_210 (ec47247_6950_1_776 P) (Nat.add ec47247_6950_1_542 ec47247_6950_1_777) ec47247_6950_1_139 (ec47247_6950_1_569 P) (Nat.mul (nat_lit 2110567) ec47247_6950_1_258) (Nat.mul (nat_lit 512) ec47247_6950_1_368) (ec47247_6950_1_818 P (nat_lit 2110567) (ec47247_6950_1_942 P)) (ec47247_6950_1_787 P (ec47247_6950_1_559 P) ec47247_6950_1_368 (nat_lit 512) (ec47247_6950_1_783 P ec47247_6950_1_131 (ec47247_6950_1_559 P) (ec47247_6950_1_540 P) (ec47247_6950_1_784 P))) (nat_lit 63) (@Eq.refl.{1} Bool Bool.true) (ec47247_6950_1_1050 P)

theorem ec47247_6950_1_1052 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_806 P) (Nat.add ec47247_6950_1_274 ec47247_6950_1_356) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_812 P ec47247_6950_1_139 (ec47247_6950_1_569 P) ec47247_6950_1_274 ec47247_6950_1_356 (ec47247_6950_1_813 P ec47247_6950_1_102 ec47247_6950_1_208 (nat_lit 2110567) (ec47247_6950_1_811 P (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 553406695424)) (ec47247_6950_1_937 P))) (ec47247_6950_1_815 P (ec47247_6950_1_559 P) ec47247_6950_1_323 (nat_lit 512) (ec47247_6950_1_807 P ec47247_6950_1_66 (ec47247_6950_1_559 P) (ec47247_6950_1_649 P) (ec47247_6950_1_809 P))) (ec47247_6950_1_1051 P)

theorem ec47247_6950_1_1053 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_806 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec47247_6950_1_469) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_814 P ec47247_6950_1_469 Bool.true (nat_lit 65535) (ec47247_6950_1_1052 P)

theorem ec47247_6950_1_1054 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_822 P) (Nat.add ec47247_6950_1_324 ec47247_6950_1_389) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_826 P ec47247_6950_1_139 (ec47247_6950_1_569 P) ec47247_6950_1_324 ec47247_6950_1_389 (ec47247_6950_1_827 P ec47247_6950_1_102 ec47247_6950_1_264 (nat_lit 2110567) (ec47247_6950_1_823 P (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 85774360)) (ec47247_6950_1_943 P))) (ec47247_6950_1_825 P (ec47247_6950_1_559 P) ec47247_6950_1_374 (nat_lit 512) (ec47247_6950_1_820 P ec47247_6950_1_112 (ec47247_6950_1_559 P) ec47247_6950_1_658 (ec47247_6950_1_821 P))) (ec47247_6950_1_1051 P)

theorem ec47247_6950_1_1055 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_806 P) ec47247_6950_1_597 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_806 P) (Nat.add ec47247_6950_1_508 ec47247_6950_1_597) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6950_1_806 P) ec47247_6950_1_508 ec47247_6950_1_597 Bool.true Bool.true (ec47247_6950_1_1053 P)

theorem ec47247_6950_1_1056 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_822 P) (Nat.mul (Nat.succ (nat_lit 9)) ec47247_6950_1_531) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_824 P ec47247_6950_1_531 Bool.true (nat_lit 9) (ec47247_6950_1_1054 P)

theorem ec47247_6950_1_1057 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_822 P) ec47247_6950_1_365 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_822 P) (Nat.add ec47247_6950_1_556 ec47247_6950_1_365) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_830 P ec47247_6950_1_556 ec47247_6950_1_365 Bool.true Bool.true (ec47247_6950_1_1056 P)

theorem ec47247_6950_1_1058 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_822 P) (Nat.add ec47247_6950_1_556 ec47247_6950_1_365) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_1057 P (ec47247_6950_1_824 P ec47247_6950_1_319 Bool.true (nat_lit 20876293) (ec47247_6950_1_826 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6950_1_102 (nat_lit 0) ec47247_6950_1_240 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6950_1_822 P)) (ec47247_6950_1_945 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec47247_6950_1_1059 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_806 P) (Nat.add ec47247_6950_1_508 ec47247_6950_1_597) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_1055 P (ec47247_6950_1_814 P ec47247_6950_1_573 Bool.true (nat_lit 511) (ec47247_6950_1_812 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_6950_1_559 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6950_1_554 P) ec47247_6950_1_147) ec47247_6950_1_361 ec47247_6950_1_428 (ec47247_6950_1_813 P (ec47247_6950_1_559 P) ec47247_6950_1_298 (nat_lit 65536) (ec47247_6950_1_811 P ec47247_6950_1_66 (ec47247_6950_1_559 P) (ec47247_6950_1_649 P) (ec47247_6950_1_809 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_6950_1_806 P) (ec47247_6950_1_554 P) ec47247_6950_1_147 ec47247_6950_1_280 ec47247_6950_1_269 (ec47247_6950_1_811 P ec47247_6950_1_11 (ec47247_6950_1_544 P) ec47247_6950_1_248 (ec47247_6950_1_906 P)) (ec47247_6950_1_837 P (nat_lit 1048576) (ec47247_6950_1_941 P))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec47247_6950_1_544 P)).2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 24) ec47247_6950_1_64 (ec47247_6950_1_645 P) (Nat.add ec47247_6950_1_267 ec47247_6950_1_394) (ec47247_6950_1_544 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6950_1_97 (nat_lit 1)) (nat_lit 0) (ec47247_6950_1_684 P (nat_lit 1) (ec47247_6950_1_544 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec47247_6950_1_849 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6950_1_681 P)) (nat_lit 4) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6950_1_681 P) ec47247_6950_1_267 ec47247_6950_1_394 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6950_1_681 P) (ec47247_6950_1_63 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6950_1_174 (nat_lit 0) (ec47247_6950_1_676 P ec47247_6950_1_26 (ec47247_6950_1_63 P) (ec47247_6950_1_574 P) (ec47247_6950_1_686 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec47247_6950_1_681 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8) ec47247_6950_1_67 (ec47247_6950_1_377 P) ec47247_6950_1_503 (ec47247_6950_1_63 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6950_1_111 (nat_lit 0) (ec47247_6950_1_797 P) (ec47247_6950_1_452 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec47247_6950_1_665 P Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6950_1_448 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (nat_lit 0) ec47247_6950_1_185 (ec47247_6950_1_452 P) (ec47247_6950_1_740 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6950_1_404 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6950_1_290 P) (ec47247_6950_1_40 P))) (ec47247_6950_1_873 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_6950_1_681 P) (ec47247_6950_1_557 P) (ec47247_6950_1_63 P) ec47247_6950_1_215 ec47247_6950_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6950_1_681 P) (ec47247_6950_1_544 P) ec47247_6950_1_125 (nat_lit 5) (ec47247_6950_1_676 P (nat_lit 1) (ec47247_6950_1_544 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec47247_6950_1_849 P))) (ec47247_6950_1_684 P ec47247_6950_1_26 (ec47247_6950_1_63 P) (ec47247_6950_1_574 P) (ec47247_6950_1_686 P)) (ec47247_6950_1_803 P)))))))

theorem ec47247_6950_1_1060 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_822 P) (Nat.add ec47247_6950_1_660 ec47247_6950_1_661) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_830 P ec47247_6950_1_660 ec47247_6950_1_661 Bool.true Bool.true (ec47247_6950_1_830 P ec47247_6950_1_383 ec47247_6950_1_539 Bool.false Bool.true (ec47247_6950_1_824 P ec47247_6950_1_355 Bool.false (nat_lit 5119) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6950_1_822 P) ec47247_6950_1_143 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6950_1_300 (nat_lit 0) (ec47247_6950_1_823 P ec47247_6950_1_37 ec47247_6950_1_143 ec47247_6950_1_245 (ec47247_6950_1_938 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec47247_6950_1_822 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec47247_6950_1_143 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec47247_6950_1_824 P ec47247_6950_1_523 Bool.true (nat_lit 32767) (ec47247_6950_1_826 P ec47247_6950_1_431 ec47247_6950_1_140 ec47247_6950_1_373 ec47247_6950_1_322 (ec47247_6950_1_827 P ec47247_6950_1_414 ec47247_6950_1_346 (nat_lit 10) (ec47247_6950_1_823 P ec47247_6950_1_80 ec47247_6950_1_414 ec47247_6950_1_440 (ec47247_6950_1_921 P))) (ec47247_6950_1_825 P ec47247_6950_1_102 ec47247_6950_1_240 (nat_lit 7) (ec47247_6950_1_945 P)) ec47247_6950_1_950))) (ec47247_6950_1_1058 P)

theorem ec47247_6950_1_1061 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6950_1_544 P) ec47247_6950_1_181 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 553406695424) ec47247_6950_1_110 (ec47247_6950_1_794 P) (Nat.add ec47247_6950_1_508 ec47247_6950_1_597) (ec47247_6950_1_544 P) ec47247_6950_1_181 (ec47247_6950_1_159 ec47247_6950_1_11) ec47247_6950_1_262 (ec47247_6950_1_807 P ec47247_6950_1_11 (ec47247_6950_1_544 P) ec47247_6950_1_248 (ec47247_6950_1_906 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec47247_6950_1_806 P) ec47247_6950_1_142 ec47247_6950_1_262 (ec47247_6950_1_837 P (nat_lit 269104000) (ec47247_6950_1_941 P))) (nat_lit 511) (@Eq.refl.{1} Bool Bool.true) (ec47247_6950_1_1059 P)

theorem ec47247_6950_1_1062 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_691 P) (Nat.add ec47247_6950_1_168 ec47247_6950_1_202) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_719 P (ec47247_6950_1_544 P) ec47247_6950_1_181 ec47247_6950_1_168 ec47247_6950_1_202 (ec47247_6950_1_704 P ec47247_6950_1_34 (ec47247_6950_1_544 P) ec47247_6950_1_288 (ec47247_6950_1_695 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6950_1_691 P) ec47247_6950_1_102 ec47247_6950_1_122 (nat_lit 269104000) (ec47247_6950_1_704 P (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076416004)) (ec47247_6950_1_854 P))) (ec47247_6950_1_1061 P)

theorem ec47247_6950_1_1063 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_691 P) ec47247_6950_1_296 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_691 P) (Nat.add ec47247_6950_1_391 ec47247_6950_1_296) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6950_1_691 P) ec47247_6950_1_391 ec47247_6950_1_296 Bool.true Bool.true (ec47247_6950_1_1062 P)

theorem ec47247_6950_1_1064 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_691 P) (Nat.add ec47247_6950_1_391 ec47247_6950_1_296) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_1063 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6950_1_691 P) ec47247_6950_1_192 Bool.true (nat_lit 269103999) (ec47247_6950_1_719 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6950_1_102 (nat_lit 0) ec47247_6950_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6950_1_691 P)) (ec47247_6950_1_689 P (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076416004)) (ec47247_6950_1_854 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec47247_6950_1_1065 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6950_1_554 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076416004) ec47247_6950_1_52 (ec47247_6950_1_651 P) (Nat.add ec47247_6950_1_391 ec47247_6950_1_296) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6950_1_554 P) (nat_lit 0) ec47247_6950_1_223 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec47247_6950_1_691 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec47247_6950_1_691 P) (ec47247_6950_1_544 P) ec47247_6950_1_223 (ec47247_6950_1_689 P ec47247_6950_1_34 (ec47247_6950_1_544 P) ec47247_6950_1_288 (ec47247_6950_1_695 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec47247_6950_1_1064 P)

theorem ec47247_6950_1_1066 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (ec47247_6950_1_544 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec47247_6950_1_102)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec47247_6950_1_544 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec47247_6950_1_102) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.true Bool.false (nat_lit 0) (nat_lit 64) (ec47247_6950_1_544 P) ec47247_6950_1_102 (ec47247_6950_1_1065 P)

theorem ec47247_6950_1_1067 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6950_1_527 (ec47247_6950_1_559 P) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6950_1_554 P) ec47247_6950_1_138 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6950_1_554 P) ec47247_6950_1_138) (ec47247_6950_1_559 P) ec47247_6950_1_527 (ec47247_6950_1_1066 P)

theorem ec47247_6950_1_1068 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6950_1_527 (ec47247_6950_1_559 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 85774360) ec47247_6950_1_184 (ec47247_6950_1_800 P) (Nat.add ec47247_6950_1_660 ec47247_6950_1_661) ec47247_6950_1_527 (ec47247_6950_1_559 P) (Nat.add ec47247_6950_1_305 ec47247_6950_1_366) (ec47247_6950_1_230 ec47247_6950_1_112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_6950_1_822 P) ec47247_6950_1_143 ec47247_6950_1_434 ec47247_6950_1_305 ec47247_6950_1_366 (ec47247_6950_1_820 P ec47247_6950_1_37 ec47247_6950_1_143 ec47247_6950_1_245 (ec47247_6950_1_938 P)) (ec47247_6950_1_825 P ec47247_6950_1_414 ec47247_6950_1_339 (nat_lit 64) (ec47247_6950_1_820 P ec47247_6950_1_80 ec47247_6950_1_414 ec47247_6950_1_440 (ec47247_6950_1_921 P)))) (ec47247_6950_1_823 P ec47247_6950_1_112 (ec47247_6950_1_559 P) ec47247_6950_1_658 (ec47247_6950_1_821 P)) (nat_lit 5119) (@Eq.refl.{1} Bool Bool.true) (ec47247_6950_1_1060 P)

theorem ec47247_6950_1_1069 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_924 P) (Nat.add ec47247_6950_1_872 ec47247_6950_1_902) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_1034 P (ec47247_6950_1_1049 P)

theorem ec47247_6950_1_1076 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6950_1_554 P) ec47247_6950_1_138 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_1067 P (ec47247_6950_1_1068 P)

theorem ec47247_6950_1_1077 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6950_1_138 (ec47247_6950_1_554 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec47247_6950_1_554 P) ec47247_6950_1_138 (ec47247_6950_1_1076 P)

theorem ec47247_6950_1_1078 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_886 P) (Nat.add ec47247_6950_1_413 ec47247_6950_1_473) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_891 P ec47247_6950_1_138 (ec47247_6950_1_554 P) ec47247_6950_1_413 ec47247_6950_1_473 (ec47247_6950_1_893 P ec47247_6950_1_102 ec47247_6950_1_388 (nat_lit 18446744073709551616) (ec47247_6950_1_889 P (nat_lit 1) ec47247_6950_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 221360928884514619560)) (ec47247_6950_1_972 P))) (ec47247_6950_1_963 P) (ec47247_6950_1_1077 P)

theorem ec47247_6950_1_1079 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6950_1_886 P) (Nat.mul (Nat.succ (nat_lit 2)) ec47247_6950_1_641) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6950_1_892 P ec47247_6950_1_641 Bool.true (nat_lit 2) (ec47247_6950_1_1078 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportSchedule
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec91734_3117_1_937 :
    Nat :=
  Nat.add ec91734_3117_1_809 ec91734_3117_1_804

omit h in
@[reducible] noncomputable def ec91734_3117_1_938 :
    Nat :=
  ec91734_3117_1_16 ec91734_3117_1_937

omit h in
@[reducible] noncomputable def ec91734_3117_1_988 :
    Nat :=
  Nat.add ec91734_3117_1_942 ec91734_3117_1_812

omit h in
@[reducible] noncomputable def ec91734_3117_1_992 :
    Nat :=
  ec91734_3117_1_16 ec91734_3117_1_988

omit h in
@[reducible] noncomputable def ec91734_3117_1_1016 :
    Nat :=
  Nat.add ec91734_3117_1_992 ec91734_3117_1_938

omit h in
@[reducible] noncomputable def ec91734_3117_1_1032 :
    Nat :=
  Nat.add ec91734_3117_1_1016 ec91734_3117_1_985

omit h in
@[reducible] noncomputable def ec91734_3117_1_1057 :
    Nat :=
  Nat.add ec91734_3117_1_1035 ec91734_3117_1_1032

omit h in
@[reducible] noncomputable def ec91734_3117_1_1079 :
    Nat :=
  Nat.add ec91734_3117_1_1074 ec91734_3117_1_1057

omit h in
theorem ec91734_3117_1_1152 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (ec91734_3117_1_94 P u) ec91734_3117_1_804 → @LT.lt.{0} Real Real.instLT (ec91734_3117_1_792 P) (ec91734_3117_1_94 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_809 ec91734_3117_1_804) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1066 P u (ec91734_3117_1_792 P) (ec91734_3117_1_94 P u) ec91734_3117_1_809 ec91734_3117_1_804 (ec91734_3117_1_1146 P u)

omit h in
theorem ec91734_3117_1_1182 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec91734_3117_1_73) (Nat.mul (nat_lit 3) ec91734_3117_1_794) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1075 P u (nat_lit 3) (ec91734_3117_1_1175 P u)

omit h in
theorem ec91734_3117_1_1189 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec91734_3117_1_73) ec91734_3117_1_799 → @Eq.{1} Real ec91734_3117_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec91734_3117_1_73) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_791 ec91734_3117_1_799) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1072 P u ec91734_3117_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec91734_3117_1_73) ec91734_3117_1_791 ec91734_3117_1_799 (ec91734_3117_1_1185 P u)

omit h in
theorem ec91734_3117_1_1204 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_512 P))) ec91734_3117_1_779 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1069 P u (ec91734_3117_1_512 P) ec91734_3117_1_779 (ec91734_3117_1_1199 P u)

omit h in
theorem ec91734_3117_1_1212 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (ec91734_3117_1_527 P) ec91734_3117_1_776 → @Eq.{1} Real (ec91734_3117_1_527 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_512 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_779 ec91734_3117_1_776) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1070 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_512 P)) (ec91734_3117_1_527 P) ec91734_3117_1_779 ec91734_3117_1_776 (ec91734_3117_1_1204 P u)

omit h in
theorem ec91734_3117_1_1215 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (ec91734_3117_1_605 P) ec91734_3117_1_754 → @Eq.{1} Real (ec91734_3117_1_605 P) (ec91734_3117_1_527 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_775 ec91734_3117_1_754) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1070 P u (ec91734_3117_1_527 P) (ec91734_3117_1_605 P) ec91734_3117_1_775 ec91734_3117_1_754 (ec91734_3117_1_1209 P u)

omit h in
theorem ec91734_3117_1_1219 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (ec91734_3117_1_792 P) ec91734_3117_1_812 → @Eq.{1} Real (ec91734_3117_1_792 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_3117_1_680 P) ec91734_3117_1_74) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_942 ec91734_3117_1_812) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1070 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_3117_1_680 P) ec91734_3117_1_74) (ec91734_3117_1_792 P) ec91734_3117_1_942 ec91734_3117_1_812 (ec91734_3117_1_1213 P u)

omit h in
theorem ec91734_3117_1_1234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_3117_1_471 ec91734_3117_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_814 ec91734_3117_1_798) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1143 P u (ec91734_3117_1_1171 P u)

omit h in
theorem ec91734_3117_1_1235 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_814 ec91734_3117_1_798) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1234 P u ec91734_3117_1_611

omit h in
theorem ec91734_3117_1_1236 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (ec91734_3117_1_792 P) (ec91734_3117_1_94 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_809 ec91734_3117_1_804) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1152 P u (ec91734_3117_1_1164 P u)

omit h in
theorem ec91734_3117_1_1237 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_693 P)) ec91734_3117_1_763 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_3117_1_605 P) (ec91734_3117_1_693 P))) (Nat.add ec91734_3117_1_753 ec91734_3117_1_763) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1065 P u (ec91734_3117_1_605 P) (ec91734_3117_1_693 P) ec91734_3117_1_753 ec91734_3117_1_763 (ec91734_3117_1_1231 P u)

omit h in
theorem ec91734_3117_1_1241 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 434457687600969744488857599)) ec91734_3117_1_936) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_936 Bool.false (nat_lit 434457687600969744488857599) (ec91734_3117_1_1235 P u)

omit h in
theorem ec91734_3117_1_1245 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (ec91734_3117_1_680 P) ec91734_3117_1_807 → @LE.le.{0} Real Real.instLE (ec91734_3117_1_838 P) (ec91734_3117_1_680 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_737 ec91734_3117_1_807) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1073 P u (ec91734_3117_1_838 P) (ec91734_3117_1_680 P) ec91734_3117_1_737 ec91734_3117_1_807 (ec91734_3117_1_1240 P u)

omit h in
theorem ec91734_3117_1_1256 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 230) (ec91734_3117_1_107 P))) (Nat.mul (nat_lit 230) ec91734_3117_1_715) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1067 P u (ec91734_3117_1_107 P) ec91734_3117_1_715 (nat_lit 230) (ec91734_3117_1_1251 P u)

omit h in
theorem ec91734_3117_1_1261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (ec91734_3117_1_434 P) ec91734_3117_1_770 → @Eq.{1} Real (ec91734_3117_1_434 P) (ec91734_3117_1_156 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_723 ec91734_3117_1_770) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1070 P u (ec91734_3117_1_156 P) (ec91734_3117_1_434 P) ec91734_3117_1_723 ec91734_3117_1_770 (ec91734_3117_1_1256 P u)

omit h in
theorem ec91734_3117_1_1270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_675 P))) ec91734_3117_1_696 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1069 P u (ec91734_3117_1_675 P) ec91734_3117_1_696 (ec91734_3117_1_1263 P u)

omit h in
theorem ec91734_3117_1_1276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (ec91734_3117_1_693 P) ec91734_3117_1_762 → @Eq.{1} Real (ec91734_3117_1_693 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_675 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_696 ec91734_3117_1_762) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1070 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_675 P)) (ec91734_3117_1_693 P) ec91734_3117_1_696 ec91734_3117_1_762 (ec91734_3117_1_1270 P u)

omit h in
theorem ec91734_3117_1_1282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) ec91734_3117_1_73 ec91734_3117_1_794 → @Eq.{1} Real ec91734_3117_1_73 ec91734_3117_1_430 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_677 ec91734_3117_1_794) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1070 P u ec91734_3117_1_430 ec91734_3117_1_73 ec91734_3117_1_677 ec91734_3117_1_794 (ec91734_3117_1_1272 P u)

omit h in
theorem ec91734_3117_1_1283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_3117_1_792 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_3117_1_680 P) ec91734_3117_1_74) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_942 ec91734_3117_1_812) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1219 P u (ec91734_3117_1_1147 P u)

omit h in
theorem ec91734_3117_1_1295 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_3117_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec91734_3117_1_73) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_791 ec91734_3117_1_799) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1189 P u (ec91734_3117_1_1182 P u)

omit h in
theorem ec91734_3117_1_1296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_791 ec91734_3117_1_799) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1295 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 8) (nat_lit 3) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true))

omit h in
theorem ec91734_3117_1_1300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 28823037615171174399)) ec91734_3117_1_931) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_931 Bool.false (nat_lit 28823037615171174399) (ec91734_3117_1_1296 P u)

omit h in
theorem ec91734_3117_1_1308 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_3117_1_838 P) (ec91734_3117_1_680 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_737 ec91734_3117_1_807) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1245 P u (ec91734_3117_1_1156 P u)

omit h in
theorem ec91734_3117_1_1309 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_942 ec91734_3117_1_812) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1283 P u (ec91734_3117_1_1115 P)

omit h in
theorem ec91734_3117_1_1310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_3117_1_527 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_512 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_779 ec91734_3117_1_776) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1212 P u (ec91734_3117_1_1208 P u)

omit h in
theorem ec91734_3117_1_1311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_779 ec91734_3117_1_776) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1310 P u (ec91734_3117_1_511 P).1

omit h in
theorem ec91734_3117_1_1312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 28823037615171174399)) ec91734_3117_1_988) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_988 Bool.false (nat_lit 28823037615171174399) (ec91734_3117_1_1309 P u)

omit h in
theorem ec91734_3117_1_1314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 28823037615171174399)) ec91734_3117_1_921) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_921 Bool.false (nat_lit 28823037615171174399) (ec91734_3117_1_1311 P u)

omit h in
theorem ec91734_3117_1_1315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) ec91734_3117_1_938 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_992 ec91734_3117_1_938) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u ec91734_3117_1_992 ec91734_3117_1_938 Bool.false Bool.true (ec91734_3117_1_1312 P u)

omit h in
theorem ec91734_3117_1_1316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) ec91734_3117_1_934 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_923 ec91734_3117_1_934) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u ec91734_3117_1_923 ec91734_3117_1_934 Bool.false Bool.false (ec91734_3117_1_1314 P u)

omit h in
theorem ec91734_3117_1_1317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_3117_1_605 P) (ec91734_3117_1_527 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_775 ec91734_3117_1_754) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1215 P u (ec91734_3117_1_1233 P u)

omit h in
theorem ec91734_3117_1_1318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_775 ec91734_3117_1_754) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1317 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec91734_3117_1_594 P) (ec91734_3117_1_520 P) (ec91734_3117_1_849 P))

omit h in
theorem ec91734_3117_1_1319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_737 ec91734_3117_1_807) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1308 P u (ec91734_3117_1_1111 P)

omit h in
theorem ec91734_3117_1_1320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 28823037615171174399)) ec91734_3117_1_903) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_903 Bool.false (nat_lit 28823037615171174399) (ec91734_3117_1_1318 P u)

omit h in
theorem ec91734_3117_1_1321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 28823037615171174399)) ec91734_3117_1_922) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_922 Bool.false (nat_lit 28823037615171174399) (ec91734_3117_1_1319 P u)

omit h in
theorem ec91734_3117_1_1323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) ec91734_3117_1_989 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_906 ec91734_3117_1_989) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u ec91734_3117_1_906 ec91734_3117_1_989 Bool.false Bool.false (ec91734_3117_1_1320 P u)

omit h in
theorem ec91734_3117_1_1326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) ec91734_3117_1_964 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_925 ec91734_3117_1_964) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u ec91734_3117_1_925 ec91734_3117_1_964 Bool.false Bool.false (ec91734_3117_1_1321 P u)

omit h in
theorem ec91734_3117_1_1327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_3117_1_73 ec91734_3117_1_430 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_677 ec91734_3117_1_794) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1282 P u (ec91734_3117_1_1175 P u)

omit h in
theorem ec91734_3117_1_1328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_677 ec91734_3117_1_794) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1327 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit h in
theorem ec91734_3117_1_1330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 2606745923844555160734924799)) ec91734_3117_1_885) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_885 Bool.false (nat_lit 2606745923844555160734924799) (ec91734_3117_1_1328 P u)

omit h in
theorem ec91734_3117_1_1331 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_3117_1_605 P) (ec91734_3117_1_693 P))) (Nat.add ec91734_3117_1_753 ec91734_3117_1_763) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1237 P u (ec91734_3117_1_1228 P u)

omit h in
theorem ec91734_3117_1_1335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) ec91734_3117_1_939 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_894 ec91734_3117_1_939) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u ec91734_3117_1_894 ec91734_3117_1_939 Bool.false Bool.false (ec91734_3117_1_1330 P u)

omit h in
theorem ec91734_3117_1_1336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (ec91734_3117_1_838 P) ec91734_3117_1_739 → @Eq.{1} Real (ec91734_3117_1_838 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_3117_1_605 P) (ec91734_3117_1_693 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_890 ec91734_3117_1_739) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1070 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_3117_1_605 P) (ec91734_3117_1_693 P)) (ec91734_3117_1_838 P) ec91734_3117_1_890 ec91734_3117_1_739 (ec91734_3117_1_1331 P u)

omit h in
theorem ec91734_3117_1_1338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_3117_1_434 P) (ec91734_3117_1_156 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_723 ec91734_3117_1_770) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1261 P u (ec91734_3117_1_1216 P u)

omit h in
theorem ec91734_3117_1_1339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_723 ec91734_3117_1_770) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1338 P u (ec91734_3117_1_358 P)

omit h in
theorem ec91734_3117_1_1340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 1888946593147858085478399)) ec91734_3117_1_886) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_886 Bool.false (nat_lit 1888946593147858085478399) (ec91734_3117_1_1339 P u)

omit h in
theorem ec91734_3117_1_1343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_3117_1_693 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_675 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_696 ec91734_3117_1_762) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1276 P u (ec91734_3117_1_1229 P u)

omit h in
theorem ec91734_3117_1_1344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_696 ec91734_3117_1_762) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1343 P u (ec91734_3117_1_676 P).1

omit h in
theorem ec91734_3117_1_1346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 28823037615171174399)) ec91734_3117_1_873) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_873 Bool.false (nat_lit 28823037615171174399) (ec91734_3117_1_1344 P u)

omit h in
theorem ec91734_3117_1_1350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) ec91734_3117_1_895 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_876 ec91734_3117_1_895) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u ec91734_3117_1_876 ec91734_3117_1_895 Bool.false Bool.false (ec91734_3117_1_1346 P u)

omit h in
theorem ec91734_3117_1_1361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_3117_1_838 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_3117_1_605 P) (ec91734_3117_1_693 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_890 ec91734_3117_1_739) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1336 P u (ec91734_3117_1_1239 P u)

omit h in
theorem ec91734_3117_1_1362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_894 ec91734_3117_1_939) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1335 P u (ec91734_3117_1_1241 P u)

omit h in
theorem ec91734_3117_1_1363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_923 ec91734_3117_1_934) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1316 P u (ec91734_3117_1_1300 P u)

omit h in
theorem ec91734_3117_1_1364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) ec91734_3117_1_1001 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_1002 ec91734_3117_1_1001) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u ec91734_3117_1_1002 ec91734_3117_1_1001 Bool.false Bool.false (ec91734_3117_1_1363 P u)

omit h in
theorem ec91734_3117_1_1367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_890 ec91734_3117_1_739) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1361 P u (ec91734_3117_1_1090 P)

omit h in
theorem ec91734_3117_1_1369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ (nat_lit 28823037615171174399)) ec91734_3117_1_959) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u ec91734_3117_1_959 Bool.false (nat_lit 28823037615171174399) (ec91734_3117_1_1367 P u)

omit h in
theorem ec91734_3117_1_1375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_876 ec91734_3117_1_895) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1350 P u (ec91734_3117_1_1340 P u)

omit h in
theorem ec91734_3117_1_1378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_925 ec91734_3117_1_964) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1326 P u (ec91734_3117_1_1369 P u)

omit h in
theorem ec91734_3117_1_1382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_1002 ec91734_3117_1_1001) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1364 P u (ec91734_3117_1_1362 P u)

omit h in
theorem ec91734_3117_1_1383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_906 ec91734_3117_1_989) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1323 P u (ec91734_3117_1_1375 P u)

omit h in
theorem ec91734_3117_1_1384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) ec91734_3117_1_1028 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_1014 ec91734_3117_1_1028) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u ec91734_3117_1_1014 ec91734_3117_1_1028 Bool.false Bool.false (ec91734_3117_1_1383 P u)

omit h in
theorem ec91734_3117_1_1386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) ec91734_3117_1_1057 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_1074 ec91734_3117_1_1057) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u ec91734_3117_1_1074 ec91734_3117_1_1057 Bool.true Bool.true (ec91734_3117_1_1385 P u)

omit h in
theorem ec91734_3117_1_1387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_1009 ec91734_3117_1_1007) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1374 P u (ec91734_3117_1_1378 P u)

omit h in
theorem ec91734_3117_1_1388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) ec91734_3117_1_1032 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_1035 ec91734_3117_1_1032) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u ec91734_3117_1_1035 ec91734_3117_1_1032 Bool.false Bool.true (ec91734_3117_1_1387 P u)

omit h in
theorem ec91734_3117_1_1389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add ec91734_3117_1_1014 ec91734_3117_1_1028) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1384 P u (ec91734_3117_1_1382 P u)

omit h in
theorem ec91734_3117_1_1411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → Not (@LE.le.{0} Real Real.instLE (ec91734_3117_1_62 P u) (ec91734_3117_1_782 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec91734_3117_1_62 P u) (ec91734_3117_1_782 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) (Nat.add ec91734_3117_1_1078 ec91734_3117_1_1079) (ec91734_3117_1_1401 P u ec91734_3117_1_1078 ec91734_3117_1_1079 Bool.true Bool.true (ec91734_3117_1_1401 P u ec91734_3117_1_1040 ec91734_3117_1_1044 Bool.true Bool.false (ec91734_3117_1_1381 P u (ec91734_3117_1_1401 P u ec91734_3117_1_981 ec91734_3117_1_984 Bool.true Bool.false (ec91734_3117_1_1401 P u ec91734_3117_1_853 ec91734_3117_1_877 Bool.true Bool.false (ec91734_3117_1_1392 P u ec91734_3117_1_851 Bool.true (nat_lit 288230376151711743999999) (ec91734_3117_1_1352 P u (ec91734_3117_1_1409 P u h_1))) (ec91734_3117_1_1345 P u)) (ec91734_3117_1_1376 P u))) (ec91734_3117_1_1389 P u)) (ec91734_3117_1_1386 P u (ec91734_3117_1_1388 P u (ec91734_3117_1_1401 P u ec91734_3117_1_1016 ec91734_3117_1_985 Bool.true Bool.true (ec91734_3117_1_1315 P u (ec91734_3117_1_1392 P u ec91734_3117_1_937 Bool.true (nat_lit 28823037615171174399) (ec91734_3117_1_1236 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec91734_3117_1_786 P) (ec91734_3117_1_1397 P u) (ec91734_3117_1_1409 P u h_1) (ec91734_3117_1_1135 P))))) (ec91734_3117_1_1401 P u ec91734_3117_1_920 ec91734_3117_1_846 Bool.false Bool.true (ec91734_3117_1_1392 P u ec91734_3117_1_915 Bool.false (nat_lit 28823037615171174399) (ec91734_3117_1_1313 P u (ec91734_3117_1_1410 P u h h_1))) (ec91734_3117_1_1392 P u ec91734_3117_1_843 Bool.true (nat_lit 15624) (ec91734_3117_1_1357 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe ec91734_3117_1_113 (ec91734_3117_1_1404 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec91734_3117_1_113 (ec91734_3117_1_1404 P u)) ec91734_3117_1_190 (ec91734_3117_1_1407 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 64) ec91734_3117_1_113 (ec91734_3117_1_1397 P u) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u) (Nat.add ec91734_3117_1_716 ec91734_3117_1_525) (ec91734_3117_1_1407 P u) ec91734_3117_1_190 (Nat.add ec91734_3117_1_382 ec91734_3117_1_392) (ec91734_3117_1_248 ec91734_3117_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_3117_1_1406 P u) (ec91734_3117_1_1390 P u) ec91734_3117_1_439 ec91734_3117_1_382 ec91734_3117_1_392 (ec91734_3117_1_1405 P u ec91734_3117_1_152 (ec91734_3117_1_1390 P u) ec91734_3117_1_610 (ec91734_3117_1_1391 P u)) (ec91734_3117_1_1408 P u ec91734_3117_1_430 ec91734_3117_1_368 (nat_lit 64) (ec91734_3117_1_1405 P u ec91734_3117_1_90 ec91734_3117_1_430 ec91734_3117_1_451 (ec91734_3117_1_1399 P u)))) (ec91734_3117_1_1400 P u ec91734_3117_1_4 ec91734_3117_1_190 ec91734_3117_1_257 (ec91734_3117_1_1402 P u)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (ec91734_3117_1_1393 P u ec91734_3117_1_716 ec91734_3117_1_525 Bool.true Bool.true (ec91734_3117_1_1393 P u ec91734_3117_1_516 ec91734_3117_1_517 Bool.true Bool.true (ec91734_3117_1_1398 P u ec91734_3117_1_500 Bool.true (nat_lit 9) (ec91734_3117_1_1394 P u (ec91734_3117_1_1390 P u) ec91734_3117_1_209 ec91734_3117_1_387 ec91734_3117_1_340 (ec91734_3117_1_1400 P u ec91734_3117_1_152 (ec91734_3117_1_1390 P u) ec91734_3117_1_610 (ec91734_3117_1_1391 P u)) (ec91734_3117_1_1395 P u ec91734_3117_1_113 ec91734_3117_1_269 (nat_lit 206150144) (ec91734_3117_1_1400 P u (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8246008400)) (ec91734_3117_1_1010 P u))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS (ec91734_3117_1_1390 P u) (ec91734_3117_1_469 P) ec91734_3117_1_209 (ec91734_3117_1_1410 P u h h_1) (ec91734_3117_1_1166 P)))) (ec91734_3117_1_1398 P u ec91734_3117_1_505 Bool.true (nat_lit 63) (ec91734_3117_1_1394 P u ec91734_3117_1_438 ec91734_3117_1_183 ec91734_3117_1_391 ec91734_3117_1_320 (ec91734_3117_1_1395 P u ec91734_3117_1_430 ec91734_3117_1_372 (nat_lit 10) (ec91734_3117_1_1400 P u ec91734_3117_1_90 ec91734_3117_1_430 ec91734_3117_1_451 (ec91734_3117_1_1399 P u))) (ec91734_3117_1_1408 P u ec91734_3117_1_113 ec91734_3117_1_275 (nat_lit 7) (ec91734_3117_1_1396 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec91734_3117_1_108 ec91734_3117_1_538 (Nat.add ec91734_3117_1_279 ec91734_3117_1_228) ec91734_3117_1_438 ec91734_3117_1_183 (Nat.mul (nat_lit 10) ec91734_3117_1_212) (Nat.mul (nat_lit 7) ec91734_3117_1_158) (ec91734_3117_1_584 ec91734_3117_1_430 ec91734_3117_1_212 (nat_lit 10) (ec91734_3117_1_580 ec91734_3117_1_61 ec91734_3117_1_430 ec91734_3117_1_293 ec91734_3117_1_572)) (ec91734_3117_1_587 ec91734_3117_1_113 ec91734_3117_1_158 (nat_lit 7) (ec91734_3117_1_579 (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec91734_3117_1_841)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91734_3117_1_582 ec91734_3117_1_447 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec91734_3117_1_113) ec91734_3117_1_279 ec91734_3117_1_228 (ec91734_3117_1_587 ec91734_3117_1_430 ec91734_3117_1_210 (nat_lit 100) (ec91734_3117_1_579 ec91734_3117_1_61 ec91734_3117_1_430 ec91734_3117_1_293 ec91734_3117_1_572)) (ec91734_3117_1_584 ec91734_3117_1_113 ec91734_3117_1_162 (nat_lit 70) (ec91734_3117_1_580 (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec91734_3117_1_841)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec91734_3117_1_1393 P u ec91734_3117_1_398 ec91734_3117_1_381 Bool.false Bool.true (ec91734_3117_1_1398 P u ec91734_3117_1_362 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_3117_1_1406 P u) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_3117_1_190 (nat_lit 0) ec91734_3117_1_336 (ec91734_3117_1_1403 P u) (ec91734_3117_1_1405 P u ec91734_3117_1_4 ec91734_3117_1_190 ec91734_3117_1_257 (ec91734_3117_1_1402 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec91734_3117_1_190 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec91734_3117_1_1398 P u ec91734_3117_1_347 Bool.true (nat_lit 2061500991) (ec91734_3117_1_1394 P u OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_3117_1_113 (nat_lit 0) ec91734_3117_1_275 (ec91734_3117_1_1403 P u) (ec91734_3117_1_1396 P u) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit h in
theorem ec91734_3117_1_1412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real Real.instLE (ec91734_3117_1_62 P u) (ec91734_3117_1_782 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec91734_3117_1_62 P u) (ec91734_3117_1_782 P)) (ec91734_3117_1_1411 P u h)

omit h in
theorem ec91734_3117_1_1413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing))))) (ec91734_3117_1_62 P u) (ec91734_3117_1_782 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ @ec91734_3117_1_111 (ec91734_3117_1_62 P u) (ec91734_3117_1_782 P) (ec91734_3117_1_1412 P u h)

omit h in
theorem ec91734_3117_1_1414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) ec91734_3117_1_409 → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing)))) ec91734_3117_1_409 (ec91734_3117_1_377 (ec91734_3117_1_62 P u) (ec91734_3117_1_782 P))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ @ec91734_3117_1_100 (ec91734_3117_1_377 (ec91734_3117_1_62 P u) (ec91734_3117_1_782 P)) ec91734_3117_1_409 (ec91734_3117_1_1413 P u h)

omit h in
theorem ec91734_3117_1_1415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing)))) ec91734_3117_1_409 (ec91734_3117_1_377 (ec91734_3117_1_62 P u) (ec91734_3117_1_782 P))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_3117_1_1414 P u h ec91734_3117_1_826

omit h in
theorem ec91734_3117_1_1416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec91734_3117_1_26) (ec91734_3117_1_891 P u) ec91734_3117_1_316 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ @Eq.mp.{0} (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec91734_3117_1_26) (ec91734_3117_1_878 P u) ec91734_3117_1_316) (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec91734_3117_1_26) (ec91734_3117_1_891 P u) ec91734_3117_1_316) (@ec91734_3117_1_10 (ec91734_3117_1_878 P u) (ec91734_3117_1_891 P u) (fun (_a : Real) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real ec91734_3117_1_26) _a ec91734_3117_1_316) (@ec91734_3117_1_487 (ec91734_3117_1_62 P u) (ec91734_3117_1_782 P) (ec91734_3117_1_569 P u) (ec91734_3117_1_802 P) (@rfl.{1} Real (ec91734_3117_1_568 (ec91734_3117_1_62 P u))) (ec91734_3117_1_1047 P))) (ec91734_3117_1_1415 P u h)

omit h in
theorem ec91734_3117_1_1422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) (ec91734_3117_1_785 P) (ec91734_3117_1_449 P u) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) (a : @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) (ec91734_3117_1_785 P) (ec91734_3117_1_449 P u)) ↦ @Mathlib.Tactic.Linarith.lt_irrefl.{0} Real Real.instPreorder ec91734_3117_1_132 (ec91734_3117_1_1210 P u (@ec91734_3117_1_85 (ec91734_3117_1_75 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec91734_3117_1_27)) (ec91734_3117_1_1419 P u) (ec91734_3117_1_987 P)) (ec91734_3117_1_891 P u) ec91734_3117_1_316 (@ec91734_3117_1_85 (ec91734_3117_1_1419 P u) (ec91734_3117_1_987 P) ec91734_3117_1_316 (@Mathlib.Tactic.Linarith.mul_neg.{0} Real Real.instRing Real.partialOrder Real.instIsStrictOrderedRing (ec91734_3117_1_1421 P u) ec91734_3117_1_409 (@Eq.mp.{0} (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec91734_3117_1_26) (ec91734_3117_1_1418 P u) ec91734_3117_1_316) (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec91734_3117_1_26) (ec91734_3117_1_1421 P u) ec91734_3117_1_316) (@ec91734_3117_1_10 (ec91734_3117_1_1418 P u) (ec91734_3117_1_1421 P u) (fun (_a : Real) ↦ @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec91734_3117_1_26) _a ec91734_3117_1_316) (@Mathlib.Tactic.Linarith.without_one_mul.{0} Real ec91734_3117_1_95 (ec91734_3117_1_1418 P u) (ec91734_3117_1_1421 P u) (@ec91734_3117_1_164 ec91734_3117_1_411 (ec91734_3117_1_785 P) (ec91734_3117_1_1420 P u) (ec91734_3117_1_842 P) (ec91734_3117_1_818 P u) (@rfl.{1} Real (ec91734_3117_1_544 (ec91734_3117_1_785 P))) (@ec91734_3117_1_143 ec91734_3117_1_411 ec91734_3117_1_357 (ec91734_3117_1_1417 P u) ec91734_3117_1_607 (ec91734_3117_1_549 P u) (@rfl.{1} Real (ec91734_3117_1_544 ec91734_3117_1_357)) (@rfl.{1} Real (ec91734_3117_1_544 (ec91734_3117_1_1417 P u))))))) (@Mathlib.Tactic.Linarith.sub_neg_of_lt.{0} Real Real.instRing Real.partialOrder Real.instIsOrderedRing (ec91734_3117_1_785 P) (ec91734_3117_1_1420 P u) a)) ec91734_3117_1_826) (@Eq.mp.{0} (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec91734_3117_1_26) (ec91734_3117_1_967 P) ec91734_3117_1_316) (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec91734_3117_1_26) (ec91734_3117_1_987 P) ec91734_3117_1_316) (@ec91734_3117_1_10 (ec91734_3117_1_967 P) (ec91734_3117_1_987 P) (fun (_a : Real) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real ec91734_3117_1_26) _a ec91734_3117_1_316) (@ec91734_3117_1_487 (ec91734_3117_1_811 P) (ec91734_3117_1_785 P) (ec91734_3117_1_892 P) (ec91734_3117_1_847 P) (@ec91734_3117_1_143 ec91734_3117_1_433 (ec91734_3117_1_782 P) ec91734_3117_1_113 (ec91734_3117_1_802 P) ec91734_3117_1_589 (ec91734_3117_1_1047 P) (@rfl.{1} Real (ec91734_3117_1_568 ec91734_3117_1_113))) (@rfl.{1} Real (ec91734_3117_1_568 (ec91734_3117_1_785 P))))) (@ec91734_3117_1_100 (ec91734_3117_1_377 (ec91734_3117_1_811 P) (ec91734_3117_1_785 P)) ec91734_3117_1_409 (@ec91734_3117_1_111 (ec91734_3117_1_811 P) (ec91734_3117_1_785 P) (Real.add_one_le_exp (ec91734_3117_1_782 P))) ec91734_3117_1_826))) (ec91734_3117_1_1416 P u h)))

omit h in
theorem ec91734_3117_1_1423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) (ec91734_3117_1_449 P u) (ec91734_3117_1_785 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ @le_of_not_gt.{0} Real Real.linearOrder (ec91734_3117_1_449 P u) (ec91734_3117_1_785 P) (ec91734_3117_1_1422 P u h)

omit h in
theorem ec91734_3117_1_1424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_3117_1_62 P u) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real ec91734_3117_1_207) (ec91734_3117_1_449 P u) (ec91734_3117_1_62 P u)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real ec91734_3117_1_207) (ec91734_3117_1_785 P) (ec91734_3117_1_62 P u)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ @mul_le_mul_of_nonneg_right.{0} Real ec91734_3117_1_207 Real.instZero Real.instPreorder (ec91734_3117_1_62 P u) (ec91734_3117_1_449 P u) (ec91734_3117_1_785 P) (@IsOrderedRing.toMulPosMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing) (ec91734_3117_1_1423 P u h)

omit h in
theorem ec91734_3117_1_1425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real ec91734_3117_1_207) (ec91734_3117_1_449 P u) (ec91734_3117_1_62 P u)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real ec91734_3117_1_207) (ec91734_3117_1_785 P) (ec91734_3117_1_62 P u)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_3117_1_1424 P u h (@LT.lt.le.{0} Real Real.instPreorder ec91734_3117_1_132 (ec91734_3117_1_62 P u) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.costBound_pos P u))

omit h in
theorem ec91734_3117_1_1426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real Real.instLE (ec91734_3117_1_243 P u (ec91734_3117_1_407 P u)) (ec91734_3117_1_808 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec91734_3117_1_243 P u (ec91734_3117_1_407 P u)) (ec91734_3117_1_808 P u)) (@LE.le.{0} Real Real.instLE (ec91734_3117_1_567 P u) (ec91734_3117_1_808 P u)) ((by (try delta Monoid.toMulOneClass Real.instMonoid); exact (@ec91734_3117_1_10 (ec91734_3117_1_499 P u) (ec91734_3117_1_567 P u) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE _a (ec91734_3117_1_808 P u)) (@Eq.symm.{1} Real (ec91734_3117_1_567 P u) (ec91734_3117_1_499 P u) (@one_add_mul.{0} Real Real.instAdd ec91734_3117_1_95 (@Distrib.rightDistribClass.{0} Real ec91734_3117_1_27) (ec91734_3117_1_62 P u) (ec91734_3117_1_62 P u)))))) (ec91734_3117_1_1425 P u h)

omit h in
theorem ec91734_3117_1_1427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real Real.instLE (ec91734_3117_1_243 P u (ec91734_3117_1_417 P u)) (ec91734_3117_1_808 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec91734_3117_1_243 P u (ec91734_3117_1_417 P u)) (ec91734_3117_1_808 P u)) (@LE.le.{0} Real Real.instLE (ec91734_3117_1_243 P u (ec91734_3117_1_407 P u)) (ec91734_3117_1_808 P u)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec91734_3117_1_243 P u (ec91734_3117_1_417 P u)) (ec91734_3117_1_808 P u)) (@LE.le.{0} Real Real.instLE (ec91734_3117_1_243 P u (ec91734_3117_1_407 P u)) (ec91734_3117_1_808 P u))) (@ec91734_3117_1_10 (ec91734_3117_1_417 P u) (ec91734_3117_1_407 P u) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec91734_3117_1_243 P u _a) (ec91734_3117_1_808 P u)) (@sq.{0} Real Real.instMonoid (ec91734_3117_1_62 P u)))) (ec91734_3117_1_1426 P u h)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma growth :
    costBound P u + costBound P u ^ 2 ≤ costBound P ((1 + 1 / (8 * P.s)) * u) := by
  exact (@Eq.mpr (@LE.le Real Real.instLE (ec91734_3117_1_243 P u (ec91734_3117_1_417 P u)) (ec91734_3117_1_720 P u)) (@LE.le Real Real.instLE (ec91734_3117_1_243 P u (ec91734_3117_1_417 P u)) (ec91734_3117_1_808 P u)) ((by (try delta One.toOfNat1 Nat.cast OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s); exact (@ec91734_3117_1_725 P u (ec91734_3117_1_808 P u) (fun (_a : Real) ↦ @LE.le Real Real.instLE (ec91734_3117_1_243 P u (ec91734_3117_1_417 P u)) _a) (@Eq.mpr (@Eq Real (ec91734_3117_1_720 P u) (ec91734_3117_1_808 P u)) (@Eq Real (ec91734_3117_1_821 P u) (ec91734_3117_1_808 P u)) (@id (@Eq Prop (@Eq Real (ec91734_3117_1_720 P u) (ec91734_3117_1_808 P u)) (@Eq Real (ec91734_3117_1_821 P u) (ec91734_3117_1_808 P u))) (@ec91734_3117_1_725 P u (ec91734_3117_1_821 P u) (fun (_a : Real) ↦ @Eq Real _a (ec91734_3117_1_808 P u)) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.costBound.eq_1 P (ec91734_3117_1_712 P u)))) (@Eq.mpr (@Eq Real (ec91734_3117_1_821 P u) (ec91734_3117_1_808 P u)) (@Eq Real (Real.exp (ec91734_3117_1_229 (Real.log (ec91734_3117_1_777 P u)) ec91734_3117_1_409)) (ec91734_3117_1_808 P u)) (@id (@Eq Prop (@Eq Real (ec91734_3117_1_821 P u) (ec91734_3117_1_808 P u)) (@Eq Real (Real.exp (ec91734_3117_1_229 (Real.log (ec91734_3117_1_777 P u)) ec91734_3117_1_409)) (ec91734_3117_1_808 P u))) (@ec91734_3117_1_10 (ec91734_3117_1_229 (ec91734_3117_1_733 P u) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (ec91734_3117_1_777 P u) (fun (_a : Real) ↦ @Eq Real (Real.exp (ec91734_3117_1_229 (Real.log _a) ec91734_3117_1_409)) (ec91734_3117_1_808 P u)) (@mul_div_assoc Real Real.instDivInvMonoid (ec91734_3117_1_659 P) u (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@Eq.mpr (@Eq Real (Real.exp (ec91734_3117_1_229 (Real.log (ec91734_3117_1_777 P u)) ec91734_3117_1_409)) (ec91734_3117_1_808 P u)) (@Eq Real (Real.exp (ec91734_3117_1_229 (ec91734_3117_1_783 P u) ec91734_3117_1_409)) (ec91734_3117_1_808 P u)) ((by (try delta MulOne.toMul MulOneClass.toMulOne Monoid.toMulOneClass DivInvMonoid.toMonoid); exact (@ec91734_3117_1_10 (Real.log (ec91734_3117_1_705 P (ec91734_3117_1_419 P u))) (ec91734_3117_1_783 P u) (fun (_a : Real) ↦ @Eq Real (Real.exp (ec91734_3117_1_229 _a ec91734_3117_1_409)) (ec91734_3117_1_808 P u)) (@Real.log_mul (ec91734_3117_1_659 P) (ec91734_3117_1_419 P u) (ec91734_3117_1_1018 P) (@ec91734_3117_1_57 (ec91734_3117_1_419 P u) (ec91734_3117_1_5 (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real ec91734_3117_1_161)))))) (@div_pos Real ec91734_3117_1_161 Real.partialOrder ec91734_3117_1_452 u (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.pos P u h) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.H_pos P))))))) (@Eq.mpr (@Eq Real (Real.exp (ec91734_3117_1_229 (ec91734_3117_1_783 P u) ec91734_3117_1_409)) (ec91734_3117_1_808 P u)) (@Eq Real (Real.exp (ec91734_3117_1_918 P u)) (ec91734_3117_1_808 P u)) (@id (@Eq Prop (@Eq Real (Real.exp (ec91734_3117_1_229 (ec91734_3117_1_783 P u) ec91734_3117_1_409)) (ec91734_3117_1_808 P u)) (@Eq Real (Real.exp (ec91734_3117_1_918 P u)) (ec91734_3117_1_808 P u))) (@ec91734_3117_1_10 (ec91734_3117_1_397 (ec91734_3117_1_388 (ec91734_3117_1_670 P) (ec91734_3117_1_426 P u)) ec91734_3117_1_409) (ec91734_3117_1_918 P u) (fun (_a : Real) ↦ @Eq Real (Real.exp _a) (ec91734_3117_1_808 P u)) (@add_div Real ec91734_3117_1_80 (ec91734_3117_1_670 P) (ec91734_3117_1_426 P u) ec91734_3117_1_409))) (@Eq.mpr (@Eq Real (Real.exp (ec91734_3117_1_918 P u)) (ec91734_3117_1_808 P u)) (@Eq Real (ec91734_3117_1_900 P u) (ec91734_3117_1_808 P u)) ((by (try delta Distrib.toAdd instDistribOfSemiring DivisionSemiring.toSemiring); exact (@ec91734_3117_1_10 (Real.exp (ec91734_3117_1_150 (ec91734_3117_1_803 P) (ec91734_3117_1_646 P u))) (ec91734_3117_1_900 P u) (fun (_a : Real) ↦ @Eq Real _a (ec91734_3117_1_808 P u)) (Real.exp_add (ec91734_3117_1_803 P) (ec91734_3117_1_646 P u))))) (@Eq.mpr (@Eq Real (ec91734_3117_1_900 P u) (ec91734_3117_1_808 P u)) (@Eq Real (ec91734_3117_1_900 P u) (ec91734_3117_1_801 P (ec91734_3117_1_565 P u))) (@id (@Eq Prop (@Eq Real (ec91734_3117_1_900 P u) (ec91734_3117_1_808 P u)) (@Eq Real (ec91734_3117_1_900 P u) (ec91734_3117_1_801 P (ec91734_3117_1_565 P u)))) (@ec91734_3117_1_10 (ec91734_3117_1_62 P u) (ec91734_3117_1_565 P u) (fun (_a : Real) ↦ @Eq Real (ec91734_3117_1_900 P u) (ec91734_3117_1_801 P _a)) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.costBound.eq_1 P u))) (@Eq.refl Real (ec91734_3117_1_900 P u))))))))))) (ec91734_3117_1_1427 P u h))

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TranslationPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

variable {P : ProbeParameters}

theorem ec86419_1889_1_410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (ec86419_1889_1_145 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_183 ec86419_1889_1_154) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_378 P ec86419_1889_1_154 (ec86419_1889_1_145 P) (ec86419_1889_1_359 P) (ec86419_1889_1_408 P)

theorem ec86419_1889_1_429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_1889_1_130 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_183 ec86419_1889_1_144) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_374 P ec86419_1889_1_144 (ec86419_1889_1_130 P) (ec86419_1889_1_349 P) (ec86419_1889_1_421 P)

theorem ec86419_1889_1_431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec86419_1889_1_130 P))) (Nat.mul (nat_lit 65536) ec86419_1889_1_239) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_385 P (ec86419_1889_1_130 P) ec86419_1889_1_239 (nat_lit 65536) (ec86419_1889_1_429 P)

theorem ec86419_1889_1_432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec86419_1889_1_32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_183 ec86419_1889_1_136) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_374 P ec86419_1889_1_136 ec86419_1889_1_32 (ec86419_1889_1_344 P) (ec86419_1889_1_428 P)

theorem ec86419_1889_1_433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) ec86419_1889_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_183 ec86419_1889_1_136) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_378 P ec86419_1889_1_136 ec86419_1889_1_32 (ec86419_1889_1_344 P) (ec86419_1889_1_428 P)

theorem ec86419_1889_1_436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_123 P) ec86419_1889_1_72) ec86419_1889_1_279 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec86419_1889_1_130 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_123 P) ec86419_1889_1_72) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_244 ec86419_1889_1_279) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_384 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec86419_1889_1_130 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_123 P) ec86419_1889_1_72) ec86419_1889_1_244 ec86419_1889_1_279 (ec86419_1889_1_431 P)

theorem ec86419_1889_1_441 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec86419_1889_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_183 ec86419_1889_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_374 P ec86419_1889_1_129 ec86419_1889_1_38 (ec86419_1889_1_339 P) (ec86419_1889_1_439 P)

theorem ec86419_1889_1_443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) ec86419_1889_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_183 ec86419_1889_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_378 P ec86419_1889_1_129 ec86419_1889_1_38 (ec86419_1889_1_339 P) (ec86419_1889_1_439 P)

theorem ec86419_1889_1_445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) ec86419_1889_1_138 ec86419_1889_1_212 → @Eq.{1} Real ec86419_1889_1_138 ec86419_1889_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_232 ec86419_1889_1_212) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_383 P ec86419_1889_1_38 ec86419_1889_1_138 ec86419_1889_1_232 ec86419_1889_1_212 (ec86419_1889_1_441 P)

theorem ec86419_1889_1_451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (ec86419_1889_1_123 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_183 ec86419_1889_1_111) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_378 P ec86419_1889_1_111 (ec86419_1889_1_123 P) (ec86419_1889_1_326 P) (ec86419_1889_1_447 P)

theorem ec86419_1889_1_454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) ec86419_1889_1_72 ec86419_1889_1_196 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_123 P) ec86419_1889_1_72) (Nat.add ec86419_1889_1_223 ec86419_1889_1_196) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_380 P (ec86419_1889_1_123 P) ec86419_1889_1_72 ec86419_1889_1_223 ec86419_1889_1_196 (ec86419_1889_1_451 P)

theorem ec86419_1889_1_464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (ec86419_1889_1_70 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_183 ec86419_1889_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_378 P ec86419_1889_1_104 (ec86419_1889_1_70 P) (ec86419_1889_1_311 P) (ec86419_1889_1_458 P)

theorem ec86419_1889_1_469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec86419_1889_1_138) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_183 ec86419_1889_1_101) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_374 P ec86419_1889_1_101 ec86419_1889_1_138 (ec86419_1889_1_276 P) (ec86419_1889_1_463 P)

theorem ec86419_1889_1_471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) ec86419_1889_1_138 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_183 ec86419_1889_1_101) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_378 P ec86419_1889_1_101 ec86419_1889_1_138 (ec86419_1889_1_276 P) (ec86419_1889_1_463 P)

theorem ec86419_1889_1_478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (ec86419_1889_1_70 P) ec86419_1889_1_218 → @LE.le.{0} Real Real.instLE ec86419_1889_1_138 (ec86419_1889_1_70 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_215 ec86419_1889_1_218) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_382 P ec86419_1889_1_138 (ec86419_1889_1_70 P) ec86419_1889_1_215 ec86419_1889_1_218 (ec86419_1889_1_469 P)

theorem ec86419_1889_1_480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec86419_1889_1_122)) (Nat.mul (nat_lit 594) ec86419_1889_1_208) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_385 P ec86419_1889_1_122 ec86419_1889_1_208 (nat_lit 594) (ec86419_1889_1_477 P)

theorem ec86419_1889_1_483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) ec86419_1889_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_1889_1_183 ec86419_1889_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_378 P ec86419_1889_1_80 ec86419_1889_1_35 (ec86419_1889_1_225 P) (ec86419_1889_1_475 P)

theorem ec86419_1889_1_487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec86419_1889_1_35) (Nat.mul (nat_lit 256) ec86419_1889_1_205) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_387 P ec86419_1889_1_35 ec86419_1889_1_205 (nat_lit 256) (ec86419_1889_1_483 P)

theorem ec86419_1889_1_488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec86419_1889_1_35)) (Nat.mul (nat_lit 6) ec86419_1889_1_204) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_385 P ec86419_1889_1_35 ec86419_1889_1_204 (nat_lit 6) (ec86419_1889_1_481 P)

theorem ec86419_1889_1_492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec86419_1889_1_35) ec86419_1889_1_210 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec86419_1889_1_122) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec86419_1889_1_35) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_214 ec86419_1889_1_210) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_382 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec86419_1889_1_122) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec86419_1889_1_35) ec86419_1889_1_214 ec86419_1889_1_210 (ec86419_1889_1_480 P)

theorem ec86419_1889_1_496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec86419_1889_1_34)) (Nat.mul (nat_lit 6) ec86419_1889_1_199) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_389 P (nat_lit 6) (ec86419_1889_1_489 P)

theorem ec86419_1889_1_498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) ec86419_1889_1_32 ec86419_1889_1_235 → @Eq.{1} Real ec86419_1889_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec86419_1889_1_35) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_209 ec86419_1889_1_235) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_383 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec86419_1889_1_35) ec86419_1889_1_32 ec86419_1889_1_209 ec86419_1889_1_235 (ec86419_1889_1_488 P)

theorem ec86419_1889_1_503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec86419_1889_1_32) ec86419_1889_1_237 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec86419_1889_1_55 ec86419_1889_1_32)) (Nat.add ec86419_1889_1_203 ec86419_1889_1_237) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_381 P ec86419_1889_1_55 ec86419_1889_1_32 ec86419_1889_1_203 ec86419_1889_1_237 (ec86419_1889_1_496 P)

theorem ec86419_1889_1_505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec86419_1889_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_1889_1_183 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_374 P (nat_lit 1) ec86419_1889_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6182055054796583236092)) (ec86419_1889_1_499 P)

theorem ec86419_1889_1_519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_33 P) ec86419_1889_1_41)) (Nat.add ec86419_1889_1_261 ec86419_1889_1_187) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_381 P (ec86419_1889_1_33 P) ec86419_1889_1_41 ec86419_1889_1_261 ec86419_1889_1_187 (ec86419_1889_1_374 P ec86419_1889_1_171 (ec86419_1889_1_33 P) (ec86419_1889_1_368 P) (ec86419_1889_1_397 P)) (ec86419_1889_1_505 P)

theorem ec86419_1889_1_522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (ec86419_1889_1_145 P) ec86419_1889_1_253 → @Eq.{1} Real (ec86419_1889_1_145 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_33 P) ec86419_1889_1_41) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_307 ec86419_1889_1_253) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_383 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_33 P) ec86419_1889_1_41) (ec86419_1889_1_145 P) ec86419_1889_1_307 ec86419_1889_1_253 (ec86419_1889_1_519 P)

theorem ec86419_1889_1_526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec86419_1889_1_70 P) (ec86419_1889_1_43 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_216 ec86419_1889_1_234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_468 P (ec86419_1889_1_437 P)

theorem ec86419_1889_1_529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_216 ec86419_1889_1_234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_526 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec86419_1889_1_48 P) (ec86419_1889_1_28 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_1889_1_133 (ec86419_1889_1_48 P) ec86419_1889_1_390 (ec86419_1889_1_139 P)))

theorem ec86419_1889_1_533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ (nat_lit 30500627273775841279)) ec86419_1889_1_300) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_386 P ec86419_1889_1_300 Bool.false (nat_lit 30500627273775841279) (ec86419_1889_1_529 P)

theorem ec86419_1889_1_534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec86419_1889_1_138 ec86419_1889_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_232 ec86419_1889_1_212) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_445 P (ec86419_1889_1_471 P)

theorem ec86419_1889_1_536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_232 ec86419_1889_1_212) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_534 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec86419_1889_1_133 Bool.false (nat_lit 1000000) (nat_lit 1) ec86419_1889_1_131)

theorem ec86419_1889_1_538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec86419_1889_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec86419_1889_1_35) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_209 ec86419_1889_1_235) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_498 P (ec86419_1889_1_433 P)

theorem ec86419_1889_1_539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_209 ec86419_1889_1_235) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_538 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

theorem ec86419_1889_1_541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ (nat_lit 30500627273775841279)) ec86419_1889_1_289) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_386 P ec86419_1889_1_289 Bool.false (nat_lit 30500627273775841279) (ec86419_1889_1_536 P)

theorem ec86419_1889_1_543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) ec86419_1889_1_332 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_305 ec86419_1889_1_332) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_379 P ec86419_1889_1_305 ec86419_1889_1_332 Bool.false Bool.false (ec86419_1889_1_533 P)

theorem ec86419_1889_1_544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec86419_1889_1_55 ec86419_1889_1_32)) (Nat.add ec86419_1889_1_203 ec86419_1889_1_237) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_503 P (ec86419_1889_1_432 P)

theorem ec86419_1889_1_545 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ (nat_lit 30500627273775841279)) ec86419_1889_1_295) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_386 P ec86419_1889_1_295 Bool.false (nat_lit 30500627273775841279) (ec86419_1889_1_539 P)

theorem ec86419_1889_1_546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) ec86419_1889_1_329 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_297 ec86419_1889_1_329) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_379 P ec86419_1889_1_297 ec86419_1889_1_329 Bool.false Bool.false (ec86419_1889_1_541 P)

theorem ec86419_1889_1_547 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) ec86419_1889_1_38 ec86419_1889_1_231 → @Eq.{1} Real ec86419_1889_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec86419_1889_1_55 ec86419_1889_1_32) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_291 ec86419_1889_1_231) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_383 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec86419_1889_1_55 ec86419_1889_1_32) ec86419_1889_1_38 ec86419_1889_1_291 ec86419_1889_1_231 (ec86419_1889_1_544 P)

theorem ec86419_1889_1_548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) ec86419_1889_1_346 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_301 ec86419_1889_1_346) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_379 P ec86419_1889_1_301 ec86419_1889_1_346 Bool.false Bool.true (ec86419_1889_1_545 P)

theorem ec86419_1889_1_549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec86419_1889_1_138 (ec86419_1889_1_70 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_215 ec86419_1889_1_218) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_478 P (ec86419_1889_1_464 P)

theorem ec86419_1889_1_550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec86419_1889_1_145 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_33 P) ec86419_1889_1_41) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_307 ec86419_1889_1_253) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_522 P (ec86419_1889_1_410 P)

theorem ec86419_1889_1_551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_307 ec86419_1889_1_253) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_550 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec86419_1889_1_141 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) Bool.false (nat_lit 10) (nat_lit 1) (ec86419_1889_1_137 P) (@Eq.refl.{1} Bool Bool.true)).1 (ec86419_1889_1_219 P))

theorem ec86419_1889_1_552 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_215 ec86419_1889_1_218) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_549 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec86419_1889_1_133 (ec86419_1889_1_48 P) (ec86419_1889_1_139 P) ec86419_1889_1_390)

theorem ec86419_1889_1_553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec86419_1889_1_331) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_386 P ec86419_1889_1_331 Bool.false (nat_lit 65535) (ec86419_1889_1_551 P)

theorem ec86419_1889_1_554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ (nat_lit 30500627273775841279)) ec86419_1889_1_285) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_386 P ec86419_1889_1_285 Bool.false (nat_lit 30500627273775841279) (ec86419_1889_1_552 P)

theorem ec86419_1889_1_558 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) ec86419_1889_1_327 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_286 ec86419_1889_1_327) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_379 P ec86419_1889_1_286 ec86419_1889_1_327 Bool.false Bool.true (ec86419_1889_1_554 P)

theorem ec86419_1889_1_559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_1889_1_375 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_123 P) ec86419_1889_1_72) (Nat.add ec86419_1889_1_223 ec86419_1889_1_196) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_454 P (ec86419_1889_1_507 P)

theorem ec86419_1889_1_567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec86419_1889_1_122) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec86419_1889_1_35) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_214 ec86419_1889_1_210) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_492 P (ec86419_1889_1_487 P)

theorem ec86419_1889_1_568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_214 ec86419_1889_1_210) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_567 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec86419_1889_1_573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ (nat_lit 714858451729121535)) ec86419_1889_1_281) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_386 P ec86419_1889_1_281 Bool.false (nat_lit 714858451729121535) (ec86419_1889_1_568 P)

theorem ec86419_1889_1_577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) ec86419_1889_1_347 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_283 ec86419_1889_1_347) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_379 P ec86419_1889_1_283 ec86419_1889_1_347 Bool.false Bool.false (ec86419_1889_1_573 P)

theorem ec86419_1889_1_582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec86419_1889_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec86419_1889_1_55 ec86419_1889_1_32) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_291 ec86419_1889_1_231) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_547 P (ec86419_1889_1_443 P)

theorem ec86419_1889_1_583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_291 ec86419_1889_1_231) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_582 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec86419_1889_1_585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ (nat_lit 30500627273775841279)) ec86419_1889_1_328) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_386 P ec86419_1889_1_328 Bool.false (nat_lit 30500627273775841279) (ec86419_1889_1_583 P)

theorem ec86419_1889_1_586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec86419_1889_1_130 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_1889_1_123 P) ec86419_1889_1_72) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_244 ec86419_1889_1_279) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_436 P (ec86419_1889_1_559 P)

theorem ec86419_1889_1_587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_244 ec86419_1889_1_279) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_586 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec86419_1889_1_123 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec86419_1889_1_123 P) (ec86419_1889_1_125 P)))

theorem ec86419_1889_1_588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.mul (Nat.succ (nat_lit 25362430)) ec86419_1889_1_325) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_386 P ec86419_1889_1_325 Bool.true (nat_lit 25362430) (ec86419_1889_1_587 P)

theorem ec86419_1889_1_597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_305 ec86419_1889_1_332) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_543 P (ec86419_1889_1_553 P)

theorem ec86419_1889_1_599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_297 ec86419_1889_1_329) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_546 P (ec86419_1889_1_585 P)

theorem ec86419_1889_1_601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_286 ec86419_1889_1_327) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_558 P (ec86419_1889_1_588 P)

theorem ec86419_1889_1_603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_334 ec86419_1889_1_350) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_566 P (ec86419_1889_1_597 P)

theorem ec86419_1889_1_604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) ec86419_1889_1_366 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_360 ec86419_1889_1_366) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_379 P ec86419_1889_1_360 ec86419_1889_1_366 Bool.true Bool.true (ec86419_1889_1_603 P)

theorem ec86419_1889_1_605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_301 ec86419_1889_1_346) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_548 P (ec86419_1889_1_601 P)

theorem ec86419_1889_1_606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_283 ec86419_1889_1_347) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_577 P (ec86419_1889_1_599 P)

theorem ec86419_1889_1_607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) ec86419_1889_1_356 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_355 ec86419_1889_1_356) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_379 P ec86419_1889_1_355 ec86419_1889_1_356 Bool.false Bool.true (ec86419_1889_1_606 P)

theorem ec86419_1889_1_609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_360 ec86419_1889_1_366) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_604 P (ec86419_1889_1_602 P)

theorem ec86419_1889_1_611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_355 ec86419_1889_1_356) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_607 P (ec86419_1889_1_605 P)

theorem ec86419_1889_1_612 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) ec86419_1889_1_391 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_372 ec86419_1889_1_391) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_379 P ec86419_1889_1_372 ec86419_1889_1_391 Bool.true Bool.true (ec86419_1889_1_611 P)

theorem ec86419_1889_1_613 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_1889_1_375 P) (Nat.add ec86419_1889_1_372 ec86419_1889_1_391) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_1889_1_612 P (ec86419_1889_1_609 P)

theorem ec86419_1889_1_614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (@LE.le.{0} Real Real.instLE (ec86419_1889_1_166 P) (ec86419_1889_1_158 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (@LE.le.{0} Real Real.instLE (ec86419_1889_1_166 P) (ec86419_1889_1_158 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 6182055054796583236092) ec86419_1889_1_183 (ec86419_1889_1_373 P) (Nat.add ec86419_1889_1_393 ec86419_1889_1_395) (ec86419_1889_1_379 P ec86419_1889_1_393 ec86419_1889_1_395 Bool.true Bool.true (ec86419_1889_1_379 P ec86419_1889_1_367 ec86419_1889_1_370 Bool.true Bool.false (ec86419_1889_1_379 P ec86419_1889_1_348 ec86419_1889_1_353 Bool.true Bool.false (ec86419_1889_1_379 P ec86419_1889_1_318 ec86419_1889_1_320 Bool.true Bool.true (ec86419_1889_1_386 P ec86419_1889_1_314 Bool.true (nat_lit 65535) (ec86419_1889_1_459 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec86419_1889_1_161 P) (ec86419_1889_1_166 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec86419_1889_1_166 P) (ec86419_1889_1_158 P) h) (ec86419_1889_1_392 P)))) (ec86419_1889_1_596 P)) (ec86419_1889_1_600 P)) (ec86419_1889_1_610 P)) (ec86419_1889_1_613 P)) (@Eq.refl.{1} Bool Bool.true)

theorem ec86419_1889_1_615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec86419_1889_1_166 P) (ec86419_1889_1_158 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec86419_1889_1_166 P) (ec86419_1889_1_158 P)) (ec86419_1889_1_614 P)

theorem ec86419_1889_1_616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Exists.{1} Real fun (v : Real) ↦ And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real v (OAI.NumberTheory.ABC.Transport.Expansion.level (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (ec86419_1889_1_121 P) t)) (And (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) v) (@LE.le.{0} Real Real.instLE v (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (ec86419_1889_1_158 P)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.cross P (ec86419_1889_1_121 P) (ec86419_1889_1_158 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span_pos P ec86419_1889_1_117) (ec86419_1889_1_615 P)

theorem ec86419_1889_1_618 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), (∀ (w : Real), And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real w (ec86419_1889_1_135 P t)) (And (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) w) (@LE.le.{0} Real Real.instLE w (ec86419_1889_1_217 P))) → @Exists.{1} Nat fun (j : Nat) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P (ec86419_1889_1_617 P j)) (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) (ec86419_1889_1_617 P j))) → @Exists.{1} Nat fun (j : Nat) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P (ec86419_1889_1_617 P j)) (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) (ec86419_1889_1_617 P j)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Exists.casesOn.{1} Real (fun (v : Real) ↦ And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real v (ec86419_1889_1_135 P t)) (And (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) v) (@LE.le.{0} Real Real.instLE v (ec86419_1889_1_217 P)))) (fun (x : @Exists.{1} Real fun (v : Real) ↦ And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real v (ec86419_1889_1_135 P t)) (And (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) v) (@LE.le.{0} Real Real.instLE v (ec86419_1889_1_217 P)))) ↦ @Exists.{1} Nat fun (j : Nat) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P (ec86419_1889_1_617 P j)) (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) (ec86419_1889_1_617 P j))) (ec86419_1889_1_616 P)

theorem ec86419_1889_1_626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (w : Real), And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real w (ec86419_1889_1_135 P t)) (And (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) w) (@LE.le.{0} Real Real.instLE w (ec86419_1889_1_217 P))) → @Exists.{1} Nat fun (j : Nat) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P (ec86419_1889_1_619 P j)) (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) (ec86419_1889_1_619 P j)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (w : Real) (h : And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real w (ec86419_1889_1_135 P t)) (And (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) w) (@LE.le.{0} Real Real.instLE w (ec86419_1889_1_217 P)))) ↦ @And.casesOn.{0} (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real w (ec86419_1889_1_135 P t)) (And (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) w) (@LE.le.{0} Real Real.instLE w (ec86419_1889_1_217 P))) (fun (x : And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real w (ec86419_1889_1_135 P t)) (And (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) w) (@LE.le.{0} Real Real.instLE w (ec86419_1889_1_217 P)))) ↦ @Exists.{1} Nat fun (j : Nat) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P (ec86419_1889_1_619 P j)) (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) (ec86419_1889_1_619 P j))) h fun (left : @Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real w (ec86419_1889_1_135 P t)) (right : And (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) w) (@LE.le.{0} Real Real.instLE w (ec86419_1889_1_217 P))) ↦ @Exists.casesOn.{1} Nat (fun (t : Nat) ↦ @Eq.{1} Real w (ec86419_1889_1_135 P t)) (fun (x : @Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real w (ec86419_1889_1_135 P t)) ↦ @Exists.{1} Nat fun (j : Nat) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P (ec86419_1889_1_620 P j)) (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) (ec86419_1889_1_620 P j))) left fun (j : Nat) (h : @Eq.{1} Real w (ec86419_1889_1_135 P j)) ↦ @Eq.ndrec.{0, 1} Real (ec86419_1889_1_621 P j) (fun (w : Real) ↦ And (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) w) (@LE.le.{0} Real Real.instLE w (ec86419_1889_1_217 P)) → @Exists.{1} Nat fun (j : Nat) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P (ec86419_1889_1_135 P j)) (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) (ec86419_1889_1_135 P j))) (fun (right : And (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) (ec86419_1889_1_621 P j)) (@LE.le.{0} Real Real.instLE (ec86419_1889_1_621 P j) (ec86419_1889_1_217 P))) ↦ @And.casesOn.{0} (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) (ec86419_1889_1_622 P j)) (@LE.le.{0} Real Real.instLE (ec86419_1889_1_622 P j) (ec86419_1889_1_217 P)) (fun (x : And (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) (ec86419_1889_1_622 P j)) (@LE.le.{0} Real Real.instLE (ec86419_1889_1_622 P j) (ec86419_1889_1_217 P))) ↦ @Exists.{1} Nat fun (j : Nat) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P (ec86419_1889_1_623 P j)) (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) (ec86419_1889_1_623 P j))) right fun (hj : @LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) (ec86419_1889_1_622 P j)) (hj' : @LE.le.{0} Real Real.instLE (ec86419_1889_1_622 P j) (ec86419_1889_1_217 P)) ↦ @Exists.intro.{1} Nat (fun (j : Nat) ↦ And (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P (ec86419_1889_1_625 P j)) (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) (ec86419_1889_1_625 P j))) j (@And.intro (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P (ec86419_1889_1_624 P j)) (@LE.le.{0} Real Real.instLE (ec86419_1889_1_158 P) (ec86419_1889_1_624 P j)) (@And.intro (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (ec86419_1889_1_27 (ec86419_1889_1_39 OAI.EcAux.ecaux_e571223870))) (ec86419_1889_1_624 P j)) (@LE.le.{0} Real Real.instLE (ec86419_1889_1_624 P j) (ec86419_1889_1_142 P)) (@ec86419_1889_1_1 (ec86419_1889_1_121 P) (ec86419_1889_1_158 P) (ec86419_1889_1_624 P j) (ec86419_1889_1_615 P) hj) (@ec86419_1889_1_1 (ec86419_1889_1_624 P j) (ec86419_1889_1_217 P) (ec86419_1889_1_142 P) hj' (ec86419_1889_1_417 P))) hj)) w (@Eq.symm.{1} Real w (ec86419_1889_1_621 P j) h) right

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma reach (P : ProbeParameters) :
    ∃ j : ℕ, Range P (level P.s (span P 387) j) ∧
      10 * P.H / P.K ≤ level P.s (span P 387) j := by
  exact (ec86419_1889_1_618 P (ec86419_1889_1_626 P))

variable {C : Setup P} {L v : ℝ} {b : Pad C L} {e : ℕ}

@[reducible] noncomputable def ec86419_2359_1_550 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec86419_2359_1_525

@[reducible] noncomputable def ec86419_2359_1_560 :
    Nat :=
  ec86419_2359_1_519 ec86419_2359_1_26

@[reducible] noncomputable def ec86419_2359_1_569 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_558

@[reducible] noncomputable def ec86419_2359_1_574 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_558

@[reducible] noncomputable def ec86419_2359_1_575 :
    Nat :=
  Nat.mul (nat_lit 100) ec86419_2359_1_560

@[reducible] noncomputable def ec86419_2359_1_576 :
    Nat :=
  ec86419_2359_1_574 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_582 :
    Nat :=
  ec86419_2359_1_519 ec86419_2359_1_84

@[reducible] noncomputable def ec86419_2359_1_584 :
    Nat :=
  ec86419_2359_1_569 (nat_lit 1)

@[reducible] noncomputable def ec86419_2359_1_598 :
    Nat :=
  ec86419_2359_1_519 ec86419_2359_1_166

@[reducible] noncomputable def ec86419_2359_1_601 :
    Nat :=
  ec86419_2359_1_574 ec86419_2359_1_10

@[reducible] noncomputable def ec86419_2359_1_613 :
    Nat :=
  ec86419_2359_1_569 ec86419_2359_1_10

@[reducible] noncomputable def ec86419_2359_1_649 :
    Nat :=
  ec86419_2359_1_519 ec86419_2359_1_280

@[reducible] noncomputable def ec86419_2359_1_652 :
    Nat :=
  ec86419_2359_1_574 ec86419_2359_1_95

@[reducible] noncomputable def ec86419_2359_1_667 :
    Nat :=
  ec86419_2359_1_569 ec86419_2359_1_95

@[reducible] noncomputable def ec86419_2359_1_695 :
    Nat :=
  ec86419_2359_1_574 ec86419_2359_1_134

@[reducible] noncomputable def ec86419_2359_1_698 :
    Nat :=
  ec86419_2359_1_519 ec86419_2359_1_323

@[reducible] noncomputable def ec86419_2359_1_717 :
    Nat :=
  ec86419_2359_1_569 ec86419_2359_1_299

@[reducible] noncomputable def ec86419_2359_1_720 :
    Nat :=
  ec86419_2359_1_519 ec86419_2359_1_439

@[reducible] noncomputable def ec86419_2359_1_725 :
    Nat :=
  ec86419_2359_1_574 ec86419_2359_1_299

@[reducible] noncomputable def ec86419_2359_1_737 :
    Nat :=
  ec86419_2359_1_569 ec86419_2359_1_411

@[reducible] noncomputable def ec86419_2359_1_746 :
    Nat :=
  ec86419_2359_1_574 ec86419_2359_1_411

@[reducible] noncomputable def ec86419_2359_1_751 :
    Nat :=
  ec86419_2359_1_569 ec86419_2359_1_440

@[reducible] noncomputable def ec86419_2359_1_756 :
    Nat :=
  ec86419_2359_1_574 ec86419_2359_1_440

@[reducible] noncomputable def ec86419_2359_1_769 :
    Nat :=
  ec86419_2359_1_569 ec86419_2359_1_518

@[reducible] noncomputable def ec86419_2359_1_771 :
    Nat :=
  Nat.add (nat_lit 0) ec86419_2359_1_756

@[reducible] noncomputable def ec86419_2359_1_778 :
    Nat :=
  ec86419_2359_1_574 ec86419_2359_1_518

@[reducible] noncomputable def ec86419_2359_1_786 :
    Nat :=
  ec86419_2359_1_574 ec86419_2359_1_540

@[reducible] noncomputable def ec86419_2359_1_790 :
    Nat :=
  Nat.mul (nat_lit 16) ec86419_2359_1_769

@[reducible] noncomputable def ec86419_2359_1_798 :
    Nat :=
  ec86419_2359_1_569 ec86419_2359_1_540

@[reducible] noncomputable def ec86419_2359_1_802 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 27)) ec86419_2359_1_771

@[reducible] noncomputable def ec86419_2359_1_841 :
    Nat :=
  Nat.add ec86419_2359_1_575 ec86419_2359_1_549

@[reducible] noncomputable def ec86419_2359_1_869 :
    Nat :=
  ec86419_2359_1_18 ec86419_2359_1_841

@[reducible] noncomputable def ec86419_2359_1_884 :
    Nat :=
  Nat.add ec86419_2359_1_582 ec86419_2359_1_603

@[reducible] noncomputable def ec86419_2359_1_900 :
    Nat :=
  Nat.add ec86419_2359_1_550 ec86419_2359_1_698

@[reducible] noncomputable def ec86419_2359_1_915 :
    Nat :=
  ec86419_2359_1_9 ec86419_2359_1_884

@[reducible] noncomputable def ec86419_2359_1_929 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 25499)) ec86419_2359_1_900

@[reducible] noncomputable def ec86419_2359_1_938 :
    Nat :=
  Nat.add ec86419_2359_1_720 ec86419_2359_1_583

@[reducible] noncomputable def ec86419_2359_1_944 :
    Nat :=
  Nat.add ec86419_2359_1_652 ec86419_2359_1_695

@[reducible] noncomputable def ec86419_2359_1_947 :
    Nat :=
  Nat.add ec86419_2359_1_698 ec86419_2359_1_647

@[reducible] noncomputable def ec86419_2359_1_950 :
    Nat :=
  Nat.add ec86419_2359_1_714 ec86419_2359_1_598

@[reducible] noncomputable def ec86419_2359_1_955 :
    Nat :=
  ec86419_2359_1_9 ec86419_2359_1_938

@[reducible] noncomputable def ec86419_2359_1_963 :
    Nat :=
  Nat.add ec86419_2359_1_746 ec86419_2359_1_601

@[reducible] noncomputable def ec86419_2359_1_969 :
    Nat :=
  ec86419_2359_1_9 ec86419_2359_1_947

@[reducible] noncomputable def ec86419_2359_1_970 :
    Nat :=
  ec86419_2359_1_9 ec86419_2359_1_950

@[reducible] noncomputable def ec86419_2359_1_1025 :
    Nat :=
  Nat.add ec86419_2359_1_798 ec86419_2359_1_576

@[reducible] noncomputable def ec86419_2359_1_1035 :
    Nat :=
  Nat.add ec86419_2359_1_695 ec86419_2359_1_756

@[reducible] noncomputable def ec86419_2359_1_1036 :
    Nat :=
  Nat.add ec86419_2359_1_725 ec86419_2359_1_746

@[reducible] noncomputable def ec86419_2359_1_1039 :
    Nat :=
  ec86419_2359_1_44 ec86419_2359_1_1025

@[reducible] noncomputable def ec86419_2359_1_1074 :
    Nat :=
  Nat.add ec86419_2359_1_751 ec86419_2359_1_778

@[reducible] noncomputable def ec86419_2359_1_1079 :
    Nat :=
  Nat.add ec86419_2359_1_778 ec86419_2359_1_778

@[reducible] noncomputable def ec86419_2359_1_1081 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 31)) ec86419_2359_1_1074

@[reducible] noncomputable def ec86419_2359_1_1098 :
    Nat :=
  Nat.add ec86419_2359_1_790 ec86419_2359_1_786

@[reducible] noncomputable def ec86419_2359_1_1112 :
    Nat :=
  Nat.add ec86419_2359_1_613 ec86419_2359_1_944

@[reducible] noncomputable def ec86419_2359_1_1113 :
    Nat :=
  Nat.add ec86419_2359_1_649 ec86419_2359_1_934

@[reducible] noncomputable def ec86419_2359_1_1114 :
    Nat :=
  Nat.add ec86419_2359_1_955 ec86419_2359_1_593

@[reducible] noncomputable def ec86419_2359_1_1116 :
    Nat :=
  ec86419_2359_1_18 ec86419_2359_1_1098

@[reducible] noncomputable def ec86419_2359_1_1132 :
    Nat :=
  ec86419_2359_1_44 ec86419_2359_1_1112

@[reducible] noncomputable def ec86419_2359_1_1137 :
    Nat :=
  ec86419_2359_1_9 ec86419_2359_1_1113

@[reducible] noncomputable def ec86419_2359_1_1156 :
    Nat :=
  Nat.add ec86419_2359_1_584 ec86419_2359_1_1036

@[reducible] noncomputable def ec86419_2359_1_1160 :
    Nat :=
  Nat.add ec86419_2359_1_717 ec86419_2359_1_963

@[reducible] noncomputable def ec86419_2359_1_1161 :
    Nat :=
  ec86419_2359_1_44 ec86419_2359_1_1156

@[reducible] noncomputable def ec86419_2359_1_1164 :
    Nat :=
  Nat.add ec86419_2359_1_667 ec86419_2359_1_1035

@[reducible] noncomputable def ec86419_2359_1_1166 :
    Nat :=
  ec86419_2359_1_44 ec86419_2359_1_1160

@[reducible] noncomputable def ec86419_2359_1_1171 :
    Nat :=
  ec86419_2359_1_44 ec86419_2359_1_1164

@[reducible] noncomputable def ec86419_2359_1_1174 :
    Nat :=
  Nat.add ec86419_2359_1_869 ec86419_2359_1_915

@[reducible] noncomputable def ec86419_2359_1_1206 :
    Nat :=
  Nat.add ec86419_2359_1_737 ec86419_2359_1_1079

@[reducible] noncomputable def ec86419_2359_1_1213 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7)) ec86419_2359_1_1206

@[reducible] noncomputable def ec86419_2359_1_1214 :
    Nat :=
  Nat.add ec86419_2359_1_969 ec86419_2359_1_929

@[reducible] noncomputable def ec86419_2359_1_1221 :
    Nat :=
  Nat.add ec86419_2359_1_1081 ec86419_2359_1_802

@[reducible] noncomputable def ec86419_2359_1_1240 :
    Nat :=
  Nat.add ec86419_2359_1_970 ec86419_2359_1_1137

@[reducible] noncomputable def ec86419_2359_1_1247 :
    Nat :=
  Nat.add ec86419_2359_1_1039 ec86419_2359_1_1161

@[reducible] noncomputable def ec86419_2359_1_1265 :
    Nat :=
  Nat.add ec86419_2359_1_1171 ec86419_2359_1_1116

@[reducible] noncomputable def ec86419_2359_1_1267 :
    Nat :=
  Nat.add ec86419_2359_1_1114 ec86419_2359_1_1174

@[reducible] noncomputable def ec86419_2359_1_1292 :
    Nat :=
  Nat.add ec86419_2359_1_1166 ec86419_2359_1_1213

@[reducible] noncomputable def ec86419_2359_1_1326 :
    Nat :=
  Nat.add ec86419_2359_1_1214 ec86419_2359_1_1240

@[reducible] noncomputable def ec86419_2359_1_1329 :
    Nat :=
  Nat.add ec86419_2359_1_1132 ec86419_2359_1_1265

@[reducible] noncomputable def ec86419_2359_1_1336 :
    Nat :=
  Nat.add ec86419_2359_1_1221 ec86419_2359_1_1247

@[reducible] noncomputable def ec86419_2359_1_1386 :
    Nat :=
  Nat.add ec86419_2359_1_1292 ec86419_2359_1_1329

theorem ec86419_2359_1_1392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 464) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 464) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 464) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v)

theorem ec86419_2359_1_1393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 464) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 464) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 464) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_558 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v)

theorem ec86419_2359_1_1394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 464) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 464) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 464) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_558 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v)

theorem ec86419_2359_1_1396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v) ec86419_2359_1_558 (ec86419_2359_1_1391 P v) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v)

theorem ec86419_2359_1_1397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1395 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1395 P v) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec86419_2359_1_1395 P v)

theorem ec86419_2359_1_1398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1395 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1395 P v) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_1395 P v)

theorem ec86419_2359_1_1399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_1395 P v)

theorem ec86419_2359_1_1400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1395 P v) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1395 P v) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1395 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec86419_2359_1_1395 P v)

theorem ec86419_2359_1_1401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_2359_1_1395 P v)

theorem ec86419_2359_1_1402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1395 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1395 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_1395 P v)

theorem ec86419_2359_1_1418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7910760) ec86419_2359_1_253 (ec86419_2359_1_1162 P) ec86419_2359_1_13 ec86419_2359_1_337 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1180 P ec86419_2359_1_13 ec86419_2359_1_216 ec86419_2359_1_337 (ec86419_2359_1_1381 P)

theorem ec86419_2359_1_1423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1881567895518374264937200) ec86419_2359_1_493 (ec86419_2359_1_1291 P v) ec86419_2359_1_439 (ec86419_2359_1_1269 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1304 P v ec86419_2359_1_439 (ec86419_2359_1_100 P v) (ec86419_2359_1_1269 P) (ec86419_2359_1_1303 P v)

theorem ec86419_2359_1_1424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7910760) ec86419_2359_1_253 (ec86419_2359_1_1162 P)) ec86419_2359_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_253 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1179 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7910760)) (ec86419_2359_1_1418 P)

theorem ec86419_2359_1_1428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1881567895518374264937200) ec86419_2359_1_493 (ec86419_2359_1_1291 P v) ec86419_2359_1_323 (ec86419_2359_1_1243 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1304 P v ec86419_2359_1_323 (ec86419_2359_1_606 P) (ec86419_2359_1_1243 P) (ec86419_2359_1_1423 P v)

theorem ec86419_2359_1_1429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1881567895518374264937200) ec86419_2359_1_493 (ec86419_2359_1_1291 P v)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_2359_1_606 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_493 ec86419_2359_1_323) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1306 P v ec86419_2359_1_323 (ec86419_2359_1_606 P) (ec86419_2359_1_1243 P) (ec86419_2359_1_1423 P v)

theorem ec86419_2359_1_1431 :
    @LT.lt.{0} Real Real.instLT ec86419_2359_1_610 ec86419_2359_1_186 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec86419_2359_1_96 ec86419_2359_1_793 (Nat.add ec86419_2359_1_333 ec86419_2359_1_240) ec86419_2359_1_610 ec86419_2359_1_186 (Nat.mul (nat_lit 10) ec86419_2359_1_286) (Nat.mul (nat_lit 7) ec86419_2359_1_153) (ec86419_2359_1_879 ec86419_2359_1_577 ec86419_2359_1_286 (nat_lit 10) (ec86419_2359_1_873 ec86419_2359_1_49 ec86419_2359_1_577 ec86419_2359_1_370 ec86419_2359_1_868)) (ec86419_2359_1_882 ec86419_2359_1_114 ec86419_2359_1_153 (nat_lit 7) (ec86419_2359_1_860 (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec86419_2359_1_1229)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec86419_2359_1_867 ec86419_2359_1_602 ec86419_2359_1_213 ec86419_2359_1_333 ec86419_2359_1_240 (ec86419_2359_1_882 ec86419_2359_1_577 ec86419_2359_1_246 (nat_lit 100) (ec86419_2359_1_860 ec86419_2359_1_49 ec86419_2359_1_577 ec86419_2359_1_370 ec86419_2359_1_868)) (ec86419_2359_1_879 ec86419_2359_1_114 ec86419_2359_1_162 (nat_lit 70) (ec86419_2359_1_873 (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec86419_2359_1_1229)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

theorem ec86419_2359_1_1433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P) ec86419_2359_1_659 (ec86419_2359_1_1351 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1369 P ec86419_2359_1_659 (ec86419_2359_1_591 P) (ec86419_2359_1_1351 P) (ec86419_2359_1_1364 P)

theorem ec86419_2359_1_1434 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_2359_1_656 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec86419_2359_1_82 ec86419_2359_1_837 (Nat.add ec86419_2359_1_420 ec86419_2359_1_548) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_2359_1_656 (nat_lit 0) (ec86419_2359_1_112 ec86419_2359_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec86419_2359_1_917) (ec86419_2359_1_918 ec86419_2359_1_37 ec86419_2359_1_656 ec86419_2359_1_339 ec86419_2359_1_916) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec86419_2359_1_917 ec86419_2359_1_420 ec86419_2359_1_548 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec86419_2359_1_917 ec86419_2359_1_230 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec86419_2359_1_917 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_2359_1_114 (nat_lit 0) ec86419_2359_1_148 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec86419_2359_1_917) (ec86419_2359_1_911 (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec86419_2359_1_1239) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec86419_2359_1_917 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec86419_2359_1_114) ec86419_2359_1_656 ec86419_2359_1_270 ec86419_2359_1_262 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec86419_2359_1_917 ec86419_2359_1_114 ec86419_2359_1_149 (nat_lit 1000000) (ec86419_2359_1_918 (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec86419_2359_1_1239)) (ec86419_2359_1_911 ec86419_2359_1_37 ec86419_2359_1_656 ec86419_2359_1_339 ec86419_2359_1_916) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec86419_2359_1_656 ec86419_2359_1_114 Bool.false (nat_lit 1000000) (nat_lit 0) ec86419_2359_1_597)))

theorem ec86419_2359_1_1435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1881567895518374264937200) ec86419_2359_1_493 (ec86419_2359_1_1291 P v) ec86419_2359_1_280 (ec86419_2359_1_1202 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1304 P v ec86419_2359_1_280 (ec86419_2359_1_673 P) (ec86419_2359_1_1202 P) (ec86419_2359_1_1428 P v)

theorem ec86419_2359_1_1436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec86419_2359_1_656) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_79 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec86419_2359_1_656 (ec86419_2359_1_79 P) (ec86419_2359_1_699 P) ec86419_2359_1_1434

theorem ec86419_2359_1_1437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec86419_2359_1_79 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_2359_1_656 (ec86419_2359_1_79 P) ec86419_2359_1_1434 (ec86419_2359_1_699 P)

theorem ec86419_2359_1_1438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_79 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_19 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec86419_2359_1_79 P) (ec86419_2359_1_19 P) (ec86419_2359_1_22 P) (ec86419_2359_1_1437 P)

theorem ec86419_2359_1_1442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v)) (ec86419_2359_1_632 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_558 ec86419_2359_1_540) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1394 P v ec86419_2359_1_540 (ec86419_2359_1_632 P) (ec86419_2359_1_1385 P v) (ec86419_2359_1_1396 P v)

theorem ec86419_2359_1_1443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v) ec86419_2359_1_540 (ec86419_2359_1_1385 P v) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1392 P v ec86419_2359_1_540 (ec86419_2359_1_632 P) (ec86419_2359_1_1385 P v) (ec86419_2359_1_1396 P v)

theorem ec86419_2359_1_1446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1881567895518374264937200) ec86419_2359_1_493 (ec86419_2359_1_1291 P v) ec86419_2359_1_166 (ec86419_2359_1_1076 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1304 P v ec86419_2359_1_166 (ec86419_2359_1_599 P) (ec86419_2359_1_1076 P) (ec86419_2359_1_1435 P v)

theorem ec86419_2359_1_1448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P) ec86419_2359_1_615 (ec86419_2359_1_1338 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1369 P ec86419_2359_1_615 (ec86419_2359_1_668 P) (ec86419_2359_1_1338 P) (ec86419_2359_1_1433 P)

theorem ec86419_2359_1_1449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1881567895518374264937200) ec86419_2359_1_493 (ec86419_2359_1_1291 P v) ec86419_2359_1_84 ec86419_2359_1_799 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1304 P v ec86419_2359_1_84 (ec86419_2359_1_672 P) ec86419_2359_1_799 (ec86419_2359_1_1446 P v)

theorem ec86419_2359_1_1451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1881567895518374264937200) ec86419_2359_1_493 (ec86419_2359_1_1291 P v) ec86419_2359_1_26 ec86419_2359_1_359 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1304 P v ec86419_2359_1_26 ec86419_2359_1_577 ec86419_2359_1_359 (ec86419_2359_1_1449 P v)

theorem ec86419_2359_1_1452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1881567895518374264937200) ec86419_2359_1_493 (ec86419_2359_1_1291 P v)) ec86419_2359_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_493 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1307 P v (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1881567895518374264937200)) (ec86419_2359_1_1451 P v)

theorem ec86419_2359_1_1453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v) ec86419_2359_1_518 (ec86419_2359_1_1379 P v) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1392 P v ec86419_2359_1_518 (ec86419_2359_1_605 P) (ec86419_2359_1_1379 P v) (ec86419_2359_1_1443 P v)

theorem ec86419_2359_1_1454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v)) (ec86419_2359_1_605 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_558 ec86419_2359_1_518) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1394 P v ec86419_2359_1_518 (ec86419_2359_1_605 P) (ec86419_2359_1_1379 P v) (ec86419_2359_1_1443 P v)

theorem ec86419_2359_1_1456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P) ec86419_2359_1_580 (ec86419_2359_1_1328 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1369 P ec86419_2359_1_580 ec86419_2359_1_52 (ec86419_2359_1_1328 P) (ec86419_2359_1_1448 P)

theorem ec86419_2359_1_1457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P) ec86419_2359_1_552 (ec86419_2359_1_1317 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1369 P ec86419_2359_1_552 ec86419_2359_1_54 (ec86419_2359_1_1317 P) (ec86419_2359_1_1456 P)

theorem ec86419_2359_1_1458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v)) (ec86419_2359_1_130 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_558 ec86419_2359_1_440) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1394 P v ec86419_2359_1_440 (ec86419_2359_1_130 P v) (ec86419_2359_1_1362 P v) (ec86419_2359_1_1453 P v)

theorem ec86419_2359_1_1459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v) ec86419_2359_1_440 (ec86419_2359_1_1362 P v) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1392 P v ec86419_2359_1_440 (ec86419_2359_1_130 P v) (ec86419_2359_1_1362 P v) (ec86419_2359_1_1453 P v)

theorem ec86419_2359_1_1462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P) ec86419_2359_1_531 (ec86419_2359_1_1295 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1369 P ec86419_2359_1_531 ec86419_2359_1_53 (ec86419_2359_1_1295 P) (ec86419_2359_1_1457 P)

theorem ec86419_2359_1_1463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v)) (ec86419_2359_1_945 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_558 ec86419_2359_1_411) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1394 P v ec86419_2359_1_411 (ec86419_2359_1_945 P) (ec86419_2359_1_1347 P v) (ec86419_2359_1_1459 P v)

theorem ec86419_2359_1_1464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v) ec86419_2359_1_411 (ec86419_2359_1_1347 P v) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1392 P v ec86419_2359_1_411 (ec86419_2359_1_945 P) (ec86419_2359_1_1347 P v) (ec86419_2359_1_1459 P v)

theorem ec86419_2359_1_1466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P) ec86419_2359_1_510 (ec86419_2359_1_1273 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1369 P ec86419_2359_1_510 ec86419_2359_1_58 (ec86419_2359_1_1273 P) (ec86419_2359_1_1462 P)

theorem ec86419_2359_1_1468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P) ec86419_2359_1_472 (ec86419_2359_1_1254 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1369 P ec86419_2359_1_472 (ec86419_2359_1_86 P) (ec86419_2359_1_1254 P) (ec86419_2359_1_1466 P)

theorem ec86419_2359_1_1469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v) ec86419_2359_1_299 (ec86419_2359_1_1316 P v) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1392 P v ec86419_2359_1_299 (ec86419_2359_1_1163 P v) (ec86419_2359_1_1316 P v) (ec86419_2359_1_1464 P v)

theorem ec86419_2359_1_1471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P) ec86419_2359_1_326 (ec86419_2359_1_1241 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1369 P ec86419_2359_1_326 (ec86419_2359_1_167 P) (ec86419_2359_1_1241 P) (ec86419_2359_1_1468 P)

theorem ec86419_2359_1_1472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v) ec86419_2359_1_134 (ec86419_2359_1_1297 P v) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1392 P v ec86419_2359_1_134 (ec86419_2359_1_12 P v) (ec86419_2359_1_1297 P v) (ec86419_2359_1_1469 P v)

theorem ec86419_2359_1_1476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P) ec86419_2359_1_264 (ec86419_2359_1_1198 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1369 P ec86419_2359_1_264 ec86419_2359_1_692 (ec86419_2359_1_1198 P) (ec86419_2359_1_1471 P)

theorem ec86419_2359_1_1477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v) ec86419_2359_1_95 (ec86419_2359_1_1275 P v) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1392 P v ec86419_2359_1_95 (ec86419_2359_1_526 P v) (ec86419_2359_1_1275 P v) (ec86419_2359_1_1472 P v)

theorem ec86419_2359_1_1478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P) ec86419_2359_1_176 (ec86419_2359_1_1072 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1369 P ec86419_2359_1_176 (ec86419_2359_1_595 P) (ec86419_2359_1_1072 P) (ec86419_2359_1_1476 P)

theorem ec86419_2359_1_1480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P) ec86419_2359_1_89 (ec86419_2359_1_843 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1369 P ec86419_2359_1_89 ec86419_2359_1_577 (ec86419_2359_1_843 P) (ec86419_2359_1_1478 P)

theorem ec86419_2359_1_1482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P)) ec86419_2359_1_577 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_679 ec86419_2359_1_89) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1366 P ec86419_2359_1_89 ec86419_2359_1_577 (ec86419_2359_1_843 P) (ec86419_2359_1_1478 P)

theorem ec86419_2359_1_1483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v) ec86419_2359_1_10 (ec86419_2359_1_1250 P v) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1392 P v ec86419_2359_1_10 (ec86419_2359_1_694 P v) (ec86419_2359_1_1250 P v) (ec86419_2359_1_1477 P v)

theorem ec86419_2359_1_1489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1395 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_1163 P v) (ec86419_2359_1_945 P)) (Nat.add ec86419_2359_1_725 ec86419_2359_1_746) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1400 P v (ec86419_2359_1_1163 P v) (ec86419_2359_1_945 P) ec86419_2359_1_725 ec86419_2359_1_746 (ec86419_2359_1_1394 P v ec86419_2359_1_299 (ec86419_2359_1_1163 P v) (ec86419_2359_1_1316 P v) (ec86419_2359_1_1464 P v)) (ec86419_2359_1_1463 P v)

theorem ec86419_2359_1_1490 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec86419_2359_1_957 (Nat.add ec86419_2359_1_763 ec86419_2359_1_1167) (Bool.or Bool.true Bool.true) :=
  ec86419_2359_1_966 ec86419_2359_1_763 ec86419_2359_1_1167 Bool.true Bool.true (ec86419_2359_1_971 ec86419_2359_1_742 Bool.true (nat_lit 38399) (ec86419_2359_1_973 ec86419_2359_1_194 ec86419_2359_1_127 ec86419_2359_1_426 ec86419_2359_1_536 (ec86419_2359_1_1082 (nat_lit 69) ec86419_2359_1_1359) (ec86419_2359_1_968 ec86419_2359_1_53 ec86419_2359_1_491 (nat_lit 100) (ec86419_2359_1_965 ec86419_2359_1_68 ec86419_2359_1_53 ec86419_2359_1_573 ec86419_2359_1_1249)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec86419_2359_1_156 ec86419_2359_1_912 (Nat.add ec86419_2359_1_666 ec86419_2359_1_710) ec86419_2359_1_194 ec86419_2359_1_127 (Nat.mul (nat_lit 69) ec86419_2359_1_226) (Nat.mul (nat_lit 100) ec86419_2359_1_424) (ec86419_2359_1_995 ec86419_2359_1_114 ec86419_2359_1_226 (nat_lit 69) (ec86419_2359_1_987 (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec86419_2359_1_1330)) (ec86419_2359_1_1004 ec86419_2359_1_53 ec86419_2359_1_424 (nat_lit 100) (ec86419_2359_1_980 ec86419_2359_1_93 ec86419_2359_1_53 ec86419_2359_1_785 ec86419_2359_1_991)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec86419_2359_1_984 ec86419_2359_1_666 ec86419_2359_1_710 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec86419_2359_1_984 ec86419_2359_1_194 ec86419_2359_1_602 ec86419_2359_1_330 ec86419_2359_1_445 (ec86419_2359_1_1004 ec86419_2359_1_114 ec86419_2359_1_272 (nat_lit 69) (ec86419_2359_1_980 (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec86419_2359_1_1330)) (ec86419_2359_1_995 ec86419_2359_1_577 ec86419_2359_1_372 (nat_lit 100) (ec86419_2359_1_987 ec86419_2359_1_42 ec86419_2359_1_577 ec86419_2359_1_381 ec86419_2359_1_1255)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec86419_2359_1_984 ec86419_2359_1_644 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec86419_2359_1_984 ec86419_2359_1_577 ec86419_2359_1_53 ec86419_2359_1_377 ec86419_2359_1_434 (ec86419_2359_1_980 ec86419_2359_1_42 ec86419_2359_1_577 ec86419_2359_1_381 ec86419_2359_1_1255) (ec86419_2359_1_987 ec86419_2359_1_93 ec86419_2359_1_53 ec86419_2359_1_785 ec86419_2359_1_991) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec86419_2359_1_966 ec86419_2359_1_779 ec86419_2359_1_943 Bool.true Bool.false (ec86419_2359_1_971 ec86419_2359_1_753 Bool.true (nat_lit 99) (ec86419_2359_1_973 ec86419_2359_1_182 ec86419_2359_1_118 ec86419_2359_1_432 ec86419_2359_1_557 (ec86419_2359_1_1082 (nat_lit 61479) ec86419_2359_1_1359) (ec86419_2359_1_968 ec86419_2359_1_54 ec86419_2359_1_535 (nat_lit 6400) (ec86419_2359_1_965 ec86419_2359_1_131 ec86419_2359_1_54 ec86419_2359_1_736 ec86419_2359_1_962)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec86419_2359_1_136 ec86419_2359_1_739 (Nat.add ec86419_2359_1_730 ec86419_2359_1_729) ec86419_2359_1_182 ec86419_2359_1_118 (Nat.mul (nat_lit 61479) ec86419_2359_1_268) (Nat.mul (nat_lit 6400) ec86419_2359_1_393) (ec86419_2359_1_829 ec86419_2359_1_114 ec86419_2359_1_268 (nat_lit 61479) (ec86419_2359_1_825 (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec86419_2359_1_1263)) (ec86419_2359_1_834 ec86419_2359_1_54 ec86419_2359_1_393 (nat_lit 6400) (ec86419_2359_1_820 ec86419_2359_1_31 ec86419_2359_1_54 ec86419_2359_1_322 ec86419_2359_1_1218)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec86419_2359_1_816 ec86419_2359_1_730 ec86419_2359_1_729 Bool.true Bool.false (ec86419_2359_1_832 ec86419_2359_1_685 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec86419_2359_1_816 ec86419_2359_1_188 ec86419_2359_1_111 ec86419_2359_1_367 ec86419_2359_1_512 (ec86419_2359_1_834 ec86419_2359_1_114 ec86419_2359_1_256 (nat_lit 20493) (ec86419_2359_1_820 (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec86419_2359_1_1263)) (ec86419_2359_1_829 ec86419_2359_1_52 ec86419_2359_1_457 (nat_lit 12800) (ec86419_2359_1_825 ec86419_2359_1_101 ec86419_2359_1_52 ec86419_2359_1_567 ec86419_2359_1_817)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec86419_2359_1_147 ec86419_2359_1_914 (Nat.add ec86419_2359_1_711 ec86419_2359_1_748) ec86419_2359_1_188 ec86419_2359_1_111 (Nat.mul (nat_lit 20493) ec86419_2359_1_283) (Nat.mul (nat_lit 12800) ec86419_2359_1_438) (ec86419_2359_1_997 ec86419_2359_1_114 ec86419_2359_1_283 (nat_lit 20493) (ec86419_2359_1_977 (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec86419_2359_1_1331)) (ec86419_2359_1_999 ec86419_2359_1_52 ec86419_2359_1_438 (nat_lit 12800) (ec86419_2359_1_976 ec86419_2359_1_80 ec86419_2359_1_52 ec86419_2359_1_792 ec86419_2359_1_979)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec86419_2359_1_989 ec86419_2359_1_711 ec86419_2359_1_748 Bool.true Bool.false (ec86419_2359_1_996 ec86419_2359_1_648 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec86419_2359_1_989 ec86419_2359_1_194 ec86419_2359_1_602 ec86419_2359_1_392 ec86419_2359_1_463 (ec86419_2359_1_999 ec86419_2359_1_114 ec86419_2359_1_271 (nat_lit 69) (ec86419_2359_1_976 (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec86419_2359_1_1331)) (ec86419_2359_1_997 ec86419_2359_1_577 ec86419_2359_1_400 (nat_lit 100) (ec86419_2359_1_977 ec86419_2359_1_25 ec86419_2359_1_577 ec86419_2359_1_341 ec86419_2359_1_1257)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec86419_2359_1_996 ec86419_2359_1_719 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec86419_2359_1_989 ec86419_2359_1_608 ec86419_2359_1_105 ec86419_2359_1_447 ec86419_2359_1_503 (ec86419_2359_1_999 ec86419_2359_1_577 ec86419_2359_1_396 (nat_lit 594) (ec86419_2359_1_976 ec86419_2359_1_25 ec86419_2359_1_577 ec86419_2359_1_341 ec86419_2359_1_1257)) (ec86419_2359_1_997 ec86419_2359_1_52 ec86419_2359_1_437 (nat_lit 256) (ec86419_2359_1_977 ec86419_2359_1_80 ec86419_2359_1_52 ec86419_2359_1_792 ec86419_2359_1_979)) ec86419_2359_1_423)))))) (ec86419_2359_1_832 ec86419_2359_1_684 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec86419_2359_1_816 ec86419_2359_1_121 ec86419_2359_1_54 ec86419_2359_1_506 ec86419_2359_1_328 (ec86419_2359_1_834 ec86419_2359_1_52 ec86419_2359_1_428 (nat_lit 6) (ec86419_2359_1_820 ec86419_2359_1_101 ec86419_2359_1_52 ec86419_2359_1_567 ec86419_2359_1_817)) (ec86419_2359_1_825 ec86419_2359_1_31 ec86419_2359_1_54 ec86419_2359_1_322 ec86419_2359_1_1218) ec86419_2359_1_195)))))) (ec86419_2359_1_971 ec86419_2359_1_922 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec86419_2359_1_957 ec86419_2359_1_360 ec86419_2359_1_58 ec86419_2359_1_775 ec86419_2359_1_474 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec86419_2359_1_957 ec86419_2359_1_110 ec86419_2359_1_54 ec86419_2359_1_534 ec86419_2359_1_537 (ec86419_2359_1_972 ec86419_2359_1_53 ec86419_2359_1_504 (nat_lit 6) (ec86419_2359_1_958 ec86419_2359_1_68 ec86419_2359_1_53 ec86419_2359_1_573 ec86419_2359_1_1249)) (ec86419_2359_1_958 ec86419_2359_1_131 ec86419_2359_1_54 ec86419_2359_1_736 ec86419_2359_1_962)) (ec86419_2359_1_965 ec86419_2359_1_28 ec86419_2359_1_58 ec86419_2359_1_358 ec86419_2359_1_1322) ec86419_2359_1_416)))

theorem ec86419_2359_1_1491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), @LT.lt.{0} Real Real.instLT (ec86419_2359_1_632 P) (ec86419_2359_1_1246 P v) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add ec86419_2359_1_798 ec86419_2359_1_576) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1398 P v (ec86419_2359_1_632 P) (ec86419_2359_1_1246 P v) ec86419_2359_1_798 ec86419_2359_1_576 (ec86419_2359_1_1393 P v ec86419_2359_1_540 (ec86419_2359_1_632 P) (ec86419_2359_1_1385 P v) (ec86419_2359_1_1396 P v)) (ec86419_2359_1_1394 P v (nat_lit 1) (ec86419_2359_1_1246 P v) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 464)) (ec86419_2359_1_1483 P v))

theorem ec86419_2359_1_1492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1305 P v) (Nat.add ec86419_2359_1_869 ec86419_2359_1_915) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1311 P v ec86419_2359_1_869 ec86419_2359_1_915 Bool.true Bool.false (ec86419_2359_1_1313 P v ec86419_2359_1_841 Bool.true (nat_lit 2) (ec86419_2359_1_1312 P v ec86419_2359_1_602 ec86419_2359_1_213 ec86419_2359_1_575 ec86419_2359_1_549 (ec86419_2359_1_1310 P v ec86419_2359_1_577 ec86419_2359_1_560 (nat_lit 100) (ec86419_2359_1_1306 P v ec86419_2359_1_26 ec86419_2359_1_577 ec86419_2359_1_359 (ec86419_2359_1_1449 P v))) (ec86419_2359_1_1309 P v ec86419_2359_1_114 ec86419_2359_1_543 (nat_lit 70) (ec86419_2359_1_1452 P v)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec86419_2359_1_1313 P v ec86419_2359_1_884 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec86419_2359_1_1305 P v) (ec86419_2359_1_672 P) (ec86419_2359_1_599 P) ec86419_2359_1_582 ec86419_2359_1_603 (ec86419_2359_1_1306 P v ec86419_2359_1_84 (ec86419_2359_1_672 P) ec86419_2359_1_799 (ec86419_2359_1_1446 P v)) (ec86419_2359_1_1307 P v ec86419_2359_1_166 (ec86419_2359_1_599 P) (ec86419_2359_1_1076 P) (ec86419_2359_1_1435 P v)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec86419_2359_1_599 P)).2))

theorem ec86419_2359_1_1511 :
    @LT.lt.{0} Real Real.instLT ec86419_2359_1_203 ec86419_2359_1_128 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec86419_2359_1_295 ec86419_2359_1_861 (Nat.add ec86419_2359_1_763 ec86419_2359_1_1167) ec86419_2359_1_203 ec86419_2359_1_128 (Nat.mul (nat_lit 3519) ec86419_2359_1_347) (Nat.mul (nat_lit 256) ec86419_2359_1_449) (ec86419_2359_1_968 ec86419_2359_1_114 ec86419_2359_1_347 (nat_lit 3519) (ec86419_2359_1_965 (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec86419_2359_1_1343)) (ec86419_2359_1_972 ec86419_2359_1_58 ec86419_2359_1_449 (nat_lit 256) (ec86419_2359_1_958 ec86419_2359_1_28 ec86419_2359_1_58 ec86419_2359_1_358 ec86419_2359_1_1322)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) ec86419_2359_1_1490

theorem ec86419_2359_1_1525 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec86419_2359_1_1042 (Nat.add ec86419_2359_1_361 ec86419_2359_1_462) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec86419_2359_1_1042 ec86419_2359_1_203 ec86419_2359_1_128 ec86419_2359_1_361 ec86419_2359_1_462 (ec86419_2359_1_1050 ec86419_2359_1_114 ec86419_2359_1_225 (nat_lit 3519) (ec86419_2359_1_1046 (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec86419_2359_1_1334)) (ec86419_2359_1_1051 ec86419_2359_1_58 ec86419_2359_1_408 (nat_lit 256) (ec86419_2359_1_1047 ec86419_2359_1_34 ec86419_2359_1_58 ec86419_2359_1_395 ec86419_2359_1_1272)) ec86419_2359_1_1511

theorem ec86419_2359_1_1530 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec86419_2359_1_1042 ec86419_2359_1_709 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec86419_2359_1_1042 (Nat.add ec86419_2359_1_658 ec86419_2359_1_709) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec86419_2359_1_1042 ec86419_2359_1_658 ec86419_2359_1_709 Bool.true Bool.false ec86419_2359_1_1525

theorem ec86419_2359_1_1544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P v → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add ec86419_2359_1_1081 ec86419_2359_1_802) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) (hv : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P v) ↦ ec86419_2359_1_1399 P v ec86419_2359_1_1081 ec86419_2359_1_802 Bool.false Bool.true (ec86419_2359_1_1401 P v ec86419_2359_1_1074 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec86419_2359_1_1395 P v) (ec86419_2359_1_130 P v) (ec86419_2359_1_605 P) ec86419_2359_1_751 ec86419_2359_1_778 (ec86419_2359_1_1393 P v ec86419_2359_1_440 (ec86419_2359_1_130 P v) (ec86419_2359_1_1362 P v) (ec86419_2359_1_1453 P v)) (ec86419_2359_1_1454 P v) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.strip_le P v hv))) (ec86419_2359_1_1401 P v ec86419_2359_1_771 Bool.true (nat_lit 27) (ec86419_2359_1_1398 P v OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec86419_2359_1_130 P v) (nat_lit 0) ec86419_2359_1_756 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec86419_2359_1_1395 P v)) (ec86419_2359_1_1458 P v) (Real.exp_pos (ec86419_2359_1_288 (ec86419_2359_1_17 v) (ec86419_2359_1_140 (@OfNat.ofNat.{0} Real (nat_lit 16) (@instOfNatAtLeastTwo.{0} Real (nat_lit 16) Real.instNatCast (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance))) (ec86419_2359_1_79 P))))))

theorem ec86419_2359_1_1545 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec86419_2359_1_1042 (Nat.add ec86419_2359_1_658 ec86419_2359_1_709) (Bool.or Bool.true Bool.false) :=
  ec86419_2359_1_1530 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec86419_2359_1_1042 ec86419_2359_1_653 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec86419_2359_1_1042 ec86419_2359_1_58 ec86419_2359_1_692 ec86419_2359_1_378 ec86419_2359_1_464 (ec86419_2359_1_1046 ec86419_2359_1_34 ec86419_2359_1_58 ec86419_2359_1_395 ec86419_2359_1_1272) (ec86419_2359_1_1047 ec86419_2359_1_65 ec86419_2359_1_692 ec86419_2359_1_565 ec86419_2359_1_1049) ec86419_2359_1_951))

theorem ec86419_2359_1_1554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P v → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) ec86419_2359_1_1247 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add ec86419_2359_1_1221 ec86419_2359_1_1247) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) (hv : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P v) ↦ ec86419_2359_1_1399 P v ec86419_2359_1_1221 ec86419_2359_1_1247 Bool.true Bool.true (ec86419_2359_1_1544 P v hv)

theorem ec86419_2359_1_1560 :
    @LT.lt.{0} Real Real.instLT ec86419_2359_1_203 ec86419_2359_1_723 :=
  ec86419_2359_1_247 ec86419_2359_1_956 ec86419_2359_1_954 ec86419_2359_1_203 ec86419_2359_1_723 ec86419_2359_1_389 ec86419_2359_1_516 (ec86419_2359_1_1051 ec86419_2359_1_114 ec86419_2359_1_282 (nat_lit 3519) (ec86419_2359_1_1047 (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec86419_2359_1_1334)) (ec86419_2359_1_1050 ec86419_2359_1_692 ec86419_2359_1_441 (nat_lit 256) (ec86419_2359_1_1046 ec86419_2359_1_65 ec86419_2359_1_692 ec86419_2359_1_565 ec86419_2359_1_1049)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec86419_2359_1_1545

theorem ec86419_2359_1_1570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec86419_2359_1_669 P) (ec86419_2359_1_595 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_747 ec86419_2359_1_773) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1373 P (ec86419_2359_1_669 P) (ec86419_2359_1_595 P) ec86419_2359_1_747 ec86419_2359_1_773 (ec86419_2359_1_1367 P ec86419_2359_1_7 (ec86419_2359_1_669 P) ec86419_2359_1_351 (ec86419_2359_1_1480 P)) (ec86419_2359_1_1366 P ec86419_2359_1_176 (ec86419_2359_1_595 P) (ec86419_2359_1_1072 P) (ec86419_2359_1_1476 P))

theorem ec86419_2359_1_1571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1060 P) (Nat.add ec86419_2359_1_361 ec86419_2359_1_462) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_1060 P) ec86419_2359_1_203 ec86419_2359_1_723 ec86419_2359_1_361 ec86419_2359_1_462 (ec86419_2359_1_1065 P ec86419_2359_1_114 ec86419_2359_1_225 (nat_lit 3519) (ec86419_2359_1_1057 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec86419_2359_1_1342 P))) (ec86419_2359_1_1066 P ec86419_2359_1_692 ec86419_2359_1_408 (nat_lit 256) (ec86419_2359_1_1061 P ec86419_2359_1_34 ec86419_2359_1_692 ec86419_2359_1_395 (ec86419_2359_1_1279 P))) ec86419_2359_1_1560

theorem ec86419_2359_1_1572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_747 ec86419_2359_1_773) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1570 P (ec86419_2359_1_592 P)

theorem ec86419_2359_1_1576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1060 P) ec86419_2359_1_709 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1060 P) (Nat.add ec86419_2359_1_658 ec86419_2359_1_709) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_1060 P) ec86419_2359_1_658 ec86419_2359_1_709 Bool.true Bool.false (ec86419_2359_1_1571 P)

theorem ec86419_2359_1_1585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1368 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_669 P) ec86419_2359_1_612) (Nat.add ec86419_2359_1_740 ec86419_2359_1_777) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec86419_2359_1_1368 P) (ec86419_2359_1_669 P) ec86419_2359_1_612 ec86419_2359_1_740 ec86419_2359_1_777 (ec86419_2359_1_1366 P ec86419_2359_1_7 (ec86419_2359_1_669 P) ec86419_2359_1_351 (ec86419_2359_1_1480 P)) (ec86419_2359_1_1387 P (nat_lit 8) (ec86419_2359_1_1482 P))

theorem ec86419_2359_1_1594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1060 P) (Nat.add ec86419_2359_1_658 ec86419_2359_1_709) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1576 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_2359_1_1060 P) ec86419_2359_1_653 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec86419_2359_1_1060 P) ec86419_2359_1_692 (ec86419_2359_1_167 P) ec86419_2359_1_378 ec86419_2359_1_464 (ec86419_2359_1_1057 P ec86419_2359_1_34 ec86419_2359_1_692 ec86419_2359_1_395 (ec86419_2359_1_1279 P)) (ec86419_2359_1_1061 P ec86419_2359_1_65 (ec86419_2359_1_167 P) ec86419_2359_1_850 (ec86419_2359_1_1058 P)) (ec86419_2359_1_1436 P)))

theorem ec86419_2359_1_1600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P v → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1305 P v) (Nat.add ec86419_2359_1_1114 ec86419_2359_1_1174) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) (hv : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P v) ↦ ec86419_2359_1_1311 P v ec86419_2359_1_1114 ec86419_2359_1_1174 Bool.true Bool.true (ec86419_2359_1_1311 P v ec86419_2359_1_955 ec86419_2359_1_593 Bool.false Bool.true (ec86419_2359_1_1313 P v ec86419_2359_1_938 Bool.false (nat_lit 99) (ec86419_2359_1_1308 P v (ec86419_2359_1_100 P v) (ec86419_2359_1_672 P) ec86419_2359_1_720 ec86419_2359_1_583 (ec86419_2359_1_1306 P v ec86419_2359_1_439 (ec86419_2359_1_100 P v) (ec86419_2359_1_1269 P) (ec86419_2359_1_1303 P v)) (ec86419_2359_1_1307 P v ec86419_2359_1_84 (ec86419_2359_1_672 P) ec86419_2359_1_799 (ec86419_2359_1_1446 P v)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec86419_2359_1_12 P v) (ec86419_2359_1_628 P) (@And.right (@LE.le.{0} Real Real.instLE (Real.exp (ec86419_2359_1_483 P (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance))))) (ec86419_2359_1_12 P v)) (@LE.le.{0} Real Real.instLE (ec86419_2359_1_12 P v) (ec86419_2359_1_628 P)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.admissible P v hv)) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.costBound_pos P v)))) (ec86419_2359_1_1313 P v ec86419_2359_1_564 Bool.true (nat_lit 470391973879593566207789) (ec86419_2359_1_1312 P v OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_2359_1_114 (nat_lit 0) ec86419_2359_1_543 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec86419_2359_1_1305 P v)) (ec86419_2359_1_1452 P v) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec86419_2359_1_1492 P v)

theorem ec86419_2359_1_1603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec86419_2359_1_203 (ec86419_2359_1_259 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_247 (ec86419_2359_1_992 P) ec86419_2359_1_954 ec86419_2359_1_203 (ec86419_2359_1_259 P) ec86419_2359_1_389 ec86419_2359_1_516 (ec86419_2359_1_1066 P ec86419_2359_1_114 ec86419_2359_1_282 (nat_lit 3519) (ec86419_2359_1_1061 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec86419_2359_1_1342 P))) (ec86419_2359_1_1065 P (ec86419_2359_1_167 P) ec86419_2359_1_441 (nat_lit 256) (ec86419_2359_1_1057 P ec86419_2359_1_65 (ec86419_2359_1_167 P) ec86419_2359_1_850 (ec86419_2359_1_1058 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec86419_2359_1_1594 P)

theorem ec86419_2359_1_1604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P v → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1305 P v) ec86419_2359_1_1326 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1305 P v) (Nat.add ec86419_2359_1_1267 ec86419_2359_1_1326) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) (hv : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P v) ↦ ec86419_2359_1_1311 P v ec86419_2359_1_1267 ec86419_2359_1_1326 Bool.true Bool.true (ec86419_2359_1_1600 P v hv)

theorem ec86419_2359_1_1611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_866 P) (Nat.add ec86419_2359_1_361 ec86419_2359_1_508) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_866 P) ec86419_2359_1_203 (ec86419_2359_1_259 P) ec86419_2359_1_361 ec86419_2359_1_508 (ec86419_2359_1_877 P ec86419_2359_1_114 ec86419_2359_1_225 (nat_lit 3519) (ec86419_2359_1_863 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec86419_2359_1_1276 P))) (ec86419_2359_1_874 P (ec86419_2359_1_167 P) ec86419_2359_1_464 (nat_lit 256) (ec86419_2359_1_872 P ec86419_2359_1_65 (ec86419_2359_1_167 P) (ec86419_2359_1_578 P) (ec86419_2359_1_871 P))) (ec86419_2359_1_1603 P)

theorem ec86419_2359_1_1612 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_866 P) ec86419_2359_1_707 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_866 P) (Nat.add ec86419_2359_1_677 ec86419_2359_1_707) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_866 P) ec86419_2359_1_677 ec86419_2359_1_707 Bool.true Bool.false (ec86419_2359_1_1611 P)

theorem ec86419_2359_1_1616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), @Eq.{1} Real (ec86419_2359_1_1246 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_1163 P v) (ec86419_2359_1_945 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add ec86419_2359_1_584 ec86419_2359_1_1036) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1397 P v (ec86419_2359_1_1246 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_1163 P v) (ec86419_2359_1_945 P)) ec86419_2359_1_584 ec86419_2359_1_1036 (ec86419_2359_1_1393 P v (nat_lit 1) (ec86419_2359_1_1246 P v) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 464)) (ec86419_2359_1_1483 P v)) (ec86419_2359_1_1489 P v)

theorem ec86419_2359_1_1617 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add ec86419_2359_1_584 ec86419_2359_1_1036) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1616 P v (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec86419_2359_1_1163 P v) (ec86419_2359_1_945 P))

theorem ec86419_2359_1_1625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.mul (Nat.succ (nat_lit 3)) ec86419_2359_1_1156) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1401 P v ec86419_2359_1_1156 Bool.false (nat_lit 3) (ec86419_2359_1_1617 P v)

theorem ec86419_2359_1_1629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_866 P) (Nat.add ec86419_2359_1_677 ec86419_2359_1_707) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1612 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_2359_1_866 P) ec86419_2359_1_645 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec86419_2359_1_866 P) (ec86419_2359_1_167 P) (ec86419_2359_1_86 P) ec86419_2359_1_441 ec86419_2359_1_408 (ec86419_2359_1_863 P ec86419_2359_1_65 (ec86419_2359_1_167 P) (ec86419_2359_1_578 P) (ec86419_2359_1_871 P)) (ec86419_2359_1_872 P ec86419_2359_1_34 (ec86419_2359_1_86 P) ec86419_2359_1_395 (ec86419_2359_1_1227 P)) (ec86419_2359_1_1438 P)))

theorem ec86419_2359_1_1636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec86419_2359_1_203 (ec86419_2359_1_161 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_247 (ec86419_2359_1_774 P) (Nat.add ec86419_2359_1_677 ec86419_2359_1_707) ec86419_2359_1_203 (ec86419_2359_1_161 P) ec86419_2359_1_389 (Nat.mul (nat_lit 256) ec86419_2359_1_378) (ec86419_2359_1_874 P ec86419_2359_1_114 ec86419_2359_1_282 (nat_lit 3519) (ec86419_2359_1_872 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec86419_2359_1_1276 P))) (ec86419_2359_1_877 P (ec86419_2359_1_86 P) ec86419_2359_1_378 (nat_lit 256) (ec86419_2359_1_863 P ec86419_2359_1_34 (ec86419_2359_1_86 P) ec86419_2359_1_395 (ec86419_2359_1_1227 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec86419_2359_1_1629 P)

theorem ec86419_2359_1_1640 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1008 P) (Nat.add ec86419_2359_1_398 ec86419_2359_1_480) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_1008 P) ec86419_2359_1_203 (ec86419_2359_1_161 P) ec86419_2359_1_398 ec86419_2359_1_480 (ec86419_2359_1_1033 P ec86419_2359_1_114 ec86419_2359_1_279 (nat_lit 3519) (ec86419_2359_1_1020 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3323024)) (ec86419_2359_1_1324 P))) (ec86419_2359_1_1029 P (ec86419_2359_1_86 P) ec86419_2359_1_375 (nat_lit 256) (ec86419_2359_1_1022 P ec86419_2359_1_35 (ec86419_2359_1_86 P) ec86419_2359_1_405 (ec86419_2359_1_1261 P))) (ec86419_2359_1_1636 P)

theorem ec86419_2359_1_1641 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1014 P) (Nat.add ec86419_2359_1_363 ec86419_2359_1_429) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_1014 P) ec86419_2359_1_203 (ec86419_2359_1_161 P) ec86419_2359_1_363 ec86419_2359_1_429 (ec86419_2359_1_1027 P ec86419_2359_1_114 ec86419_2359_1_261 (nat_lit 3519) (ec86419_2359_1_1011 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3474024)) (ec86419_2359_1_1325 P))) (ec86419_2359_1_1032 P (ec86419_2359_1_86 P) ec86419_2359_1_348 (nat_lit 256) (ec86419_2359_1_1021 P ec86419_2359_1_43 (ec86419_2359_1_86 P) ec86419_2359_1_383 (ec86419_2359_1_1262 P))) (ec86419_2359_1_1636 P)

theorem ec86419_2359_1_1643 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1014 P) (Nat.mul (Nat.succ (nat_lit 229)) ec86419_2359_1_663) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1031 P ec86419_2359_1_663 Bool.true (nat_lit 229) (ec86419_2359_1_1641 P)

theorem ec86419_2359_1_1644 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1008 P) (Nat.mul (Nat.succ (nat_lit 219)) ec86419_2359_1_660) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1034 P ec86419_2359_1_660 Bool.true (nat_lit 219) (ec86419_2359_1_1640 P)

theorem ec86419_2359_1_1646 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1008 P) ec86419_2359_1_734 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1008 P) (Nat.add ec86419_2359_1_712 ec86419_2359_1_734) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_1008 P) ec86419_2359_1_712 ec86419_2359_1_734 Bool.true Bool.false (ec86419_2359_1_1644 P)

theorem ec86419_2359_1_1647 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1014 P) ec86419_2359_1_727 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1014 P) (Nat.add ec86419_2359_1_706 ec86419_2359_1_727) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_1014 P) ec86419_2359_1_706 ec86419_2359_1_727 Bool.true Bool.false (ec86419_2359_1_1643 P)

theorem ec86419_2359_1_1650 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1008 P) (Nat.add ec86419_2359_1_712 ec86419_2359_1_734) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1646 P (ec86419_2359_1_1034 P ec86419_2359_1_683 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec86419_2359_1_1008 P) (ec86419_2359_1_174 P) (ec86419_2359_1_595 P) ec86419_2359_1_427 ec86419_2359_1_444 (ec86419_2359_1_1033 P (ec86419_2359_1_86 P) ec86419_2359_1_380 (nat_lit 220) (ec86419_2359_1_1020 P ec86419_2359_1_35 (ec86419_2359_1_86 P) ec86419_2359_1_405 (ec86419_2359_1_1261 P))) (ec86419_2359_1_1022 P ec86419_2359_1_70 (ec86419_2359_1_595 P) (ec86419_2359_1_587 P) (ec86419_2359_1_1007 P)) (ec86419_2359_1_488 P)))

theorem ec86419_2359_1_1651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1014 P) (Nat.add ec86419_2359_1_706 ec86419_2359_1_727) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1647 P (ec86419_2359_1_1031 P ec86419_2359_1_688 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec86419_2359_1_1014 P) (ec86419_2359_1_144 P) (ec86419_2359_1_591 P) ec86419_2359_1_475 ec86419_2359_1_451 (ec86419_2359_1_1027 P (ec86419_2359_1_86 P) ec86419_2359_1_336 (nat_lit 230) (ec86419_2359_1_1011 P ec86419_2359_1_43 (ec86419_2359_1_86 P) ec86419_2359_1_383 (ec86419_2359_1_1262 P))) (ec86419_2359_1_1021 P ec86419_2359_1_75 (ec86419_2359_1_591 P) (ec86419_2359_1_588 P) (ec86419_2359_1_1010 P)) (ec86419_2359_1_486 P)))

theorem ec86419_2359_1_1657 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec86419_2359_1_177 (ec86419_2359_1_627 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3323024) ec86419_2359_1_137 (ec86419_2359_1_930 P) (Nat.add ec86419_2359_1_712 ec86419_2359_1_734) ec86419_2359_1_177 (ec86419_2359_1_627 P) (Nat.mul (nat_lit 193545) ec86419_2359_1_278) (Nat.mul (nat_lit 64) ec86419_2359_1_442) (ec86419_2359_1_1029 P ec86419_2359_1_114 ec86419_2359_1_278 (nat_lit 193545) (ec86419_2359_1_1022 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3323024)) (ec86419_2359_1_1324 P))) (ec86419_2359_1_1033 P (ec86419_2359_1_595 P) ec86419_2359_1_442 (nat_lit 64) (ec86419_2359_1_1020 P ec86419_2359_1_70 (ec86419_2359_1_595 P) (ec86419_2359_1_587 P) (ec86419_2359_1_1007 P))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) (ec86419_2359_1_1650 P)

theorem ec86419_2359_1_1658 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec86419_2359_1_214 (ec86419_2359_1_623 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3474024) ec86419_2359_1_172 (ec86419_2359_1_932 P) (Nat.add ec86419_2359_1_706 ec86419_2359_1_727) ec86419_2359_1_214 (ec86419_2359_1_623 P) (Nat.mul (nat_lit 404685) ec86419_2359_1_269) (Nat.mul (nat_lit 128) ec86419_2359_1_430) (ec86419_2359_1_1032 P ec86419_2359_1_114 ec86419_2359_1_269 (nat_lit 404685) (ec86419_2359_1_1021 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3474024)) (ec86419_2359_1_1325 P))) (ec86419_2359_1_1027 P (ec86419_2359_1_591 P) ec86419_2359_1_430 (nat_lit 128) (ec86419_2359_1_1011 P ec86419_2359_1_75 (ec86419_2359_1_591 P) (ec86419_2359_1_588 P) (ec86419_2359_1_1010 P))) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (ec86419_2359_1_1651 P)

theorem ec86419_2359_1_1663 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1092 P) (Nat.add ec86419_2359_1_402 ec86419_2359_1_509) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1101 P ec86419_2359_1_214 (ec86419_2359_1_623 P) ec86419_2359_1_402 ec86419_2359_1_509 (ec86419_2359_1_1109 P ec86419_2359_1_114 ec86419_2359_1_293 (nat_lit 404685) (ec86419_2359_1_1083 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 106119299584)) (ec86419_2359_1_1348 P))) (ec86419_2359_1_1095 P (ec86419_2359_1_591 P) ec86419_2359_1_469 (nat_lit 128) (ec86419_2359_1_1091 P ec86419_2359_1_61 (ec86419_2359_1_591 P) (ec86419_2359_1_782 P) (ec86419_2359_1_1088 P))) (ec86419_2359_1_1658 P)

theorem ec86419_2359_1_1664 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1086 P) (Nat.add ec86419_2359_1_353 ec86419_2359_1_499) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1104 P ec86419_2359_1_177 (ec86419_2359_1_627 P) ec86419_2359_1_353 ec86419_2359_1_499 (ec86419_2359_1_1096 P ec86419_2359_1_114 ec86419_2359_1_281 (nat_lit 193545) (ec86419_2359_1_1084 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50753437952)) (ec86419_2359_1_1349 P))) (ec86419_2359_1_1094 P (ec86419_2359_1_595 P) ec86419_2359_1_435 (nat_lit 64) (ec86419_2359_1_1087 P ec86419_2359_1_83 (ec86419_2359_1_595 P) (ec86419_2359_1_780 P) (ec86419_2359_1_1090 P))) (ec86419_2359_1_1657 P)

theorem ec86419_2359_1_1665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1124 P) (Nat.add ec86419_2359_1_376 ec86419_2359_1_514) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_1124 P) ec86419_2359_1_177 (ec86419_2359_1_627 P) ec86419_2359_1_376 ec86419_2359_1_514 (ec86419_2359_1_1145 P ec86419_2359_1_114 ec86419_2359_1_276 (nat_lit 193545) (ec86419_2359_1_1123 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 774692)) (ec86419_2359_1_1354 P))) (ec86419_2359_1_1144 P (ec86419_2359_1_595 P) ec86419_2359_1_458 (nat_lit 64) (ec86419_2359_1_1125 P ec86419_2359_1_62 (ec86419_2359_1_595 P) (ec86419_2359_1_827 P) (ec86419_2359_1_1120 P))) (ec86419_2359_1_1657 P)

theorem ec86419_2359_1_1666 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1086 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec86419_2359_1_675) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1107 P ec86419_2359_1_675 Bool.true (nat_lit 65535) (ec86419_2359_1_1664 P)

theorem ec86419_2359_1_1667 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1092 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec86419_2359_1_691) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1111 P ec86419_2359_1_691 Bool.true (nat_lit 65535) (ec86419_2359_1_1663 P)

theorem ec86419_2359_1_1670 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1124 P) ec86419_2359_1_700 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1124 P) (Nat.add ec86419_2359_1_696 ec86419_2359_1_700) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_1124 P) ec86419_2359_1_696 ec86419_2359_1_700 Bool.true Bool.false (ec86419_2359_1_1665 P)

theorem ec86419_2359_1_1671 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1092 P) ec86419_2359_1_846 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1092 P) (Nat.add ec86419_2359_1_732 ec86419_2359_1_846) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_1092 P) ec86419_2359_1_732 ec86419_2359_1_846 Bool.true Bool.true (ec86419_2359_1_1667 P)

theorem ec86419_2359_1_1672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1086 P) ec86419_2359_1_844 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1086 P) (Nat.add ec86419_2359_1_733 ec86419_2359_1_844) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_1086 P) ec86419_2359_1_733 ec86419_2359_1_844 Bool.true Bool.true (ec86419_2359_1_1666 P)

theorem ec86419_2359_1_1676 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1124 P) (Nat.add ec86419_2359_1_696 ec86419_2359_1_700) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1670 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_2359_1_1124 P) ec86419_2359_1_657 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec86419_2359_1_1124 P) (ec86419_2359_1_595 P) (ec86419_2359_1_669 P) ec86419_2359_1_425 ec86419_2359_1_321 (ec86419_2359_1_1123 P ec86419_2359_1_62 (ec86419_2359_1_595 P) (ec86419_2359_1_827 P) (ec86419_2359_1_1120 P)) (ec86419_2359_1_1125 P ec86419_2359_1_33 (ec86419_2359_1_669 P) ec86419_2359_1_340 (ec86419_2359_1_1319 P)) (ec86419_2359_1_592 P)))

theorem ec86419_2359_1_1681 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1092 P) (Nat.add ec86419_2359_1_732 ec86419_2359_1_846) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1671 P (ec86419_2359_1_1111 P ec86419_2359_1_810 Bool.true (nat_lit 127) (ec86419_2359_1_1101 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec86419_2359_1_591 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_570 P) ec86419_2359_1_178) ec86419_2359_1_502 ec86419_2359_1_607 (ec86419_2359_1_1109 P (ec86419_2359_1_591 P) ec86419_2359_1_465 (nat_lit 65536) (ec86419_2359_1_1083 P ec86419_2359_1_61 (ec86419_2359_1_591 P) (ec86419_2359_1_782 P) (ec86419_2359_1_1088 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec86419_2359_1_1092 P) (ec86419_2359_1_570 P) ec86419_2359_1_178 ec86419_2359_1_373 ec86419_2359_1_325 (ec86419_2359_1_1091 P ec86419_2359_1_23 (ec86419_2359_1_570 P) ec86419_2359_1_352 (ec86419_2359_1_1302 P)) (ec86419_2359_1_1172 P (nat_lit 1048576) (ec86419_2359_1_1365 P))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec86419_2359_1_570 P)).2.1 (ec86419_2359_1_56 P ec86419_2359_1_92 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 115))).1)))

theorem ec86419_2359_1_1682 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1086 P) (Nat.add ec86419_2359_1_733 ec86419_2359_1_844) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1672 P (ec86419_2359_1_1107 P ec86419_2359_1_807 Bool.true (nat_lit 63) (ec86419_2359_1_1104 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec86419_2359_1_595 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_568 P) ec86419_2359_1_178) ec86419_2359_1_505 ec86419_2359_1_620 (ec86419_2359_1_1096 P (ec86419_2359_1_595 P) ec86419_2359_1_450 (nat_lit 65536) (ec86419_2359_1_1084 P ec86419_2359_1_83 (ec86419_2359_1_595 P) (ec86419_2359_1_780 P) (ec86419_2359_1_1090 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec86419_2359_1_1086 P) (ec86419_2359_1_568 P) ec86419_2359_1_178 ec86419_2359_1_338 ec86419_2359_1_403 (ec86419_2359_1_1087 P ec86419_2359_1_48 (ec86419_2359_1_568 P) ec86419_2359_1_397 (ec86419_2359_1_1300 P)) (ec86419_2359_1_1170 P (nat_lit 1048576) (ec86419_2359_1_1370 P))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec86419_2359_1_568 P)).2.1 (ec86419_2359_1_56 P ec86419_2359_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 110))).1)))

theorem ec86419_2359_1_1686 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec86419_2359_1_177 (ec86419_2359_1_689 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 774692) ec86419_2359_1_141 (ec86419_2359_1_1077 P) (Nat.add ec86419_2359_1_696 ec86419_2359_1_700) ec86419_2359_1_177 (ec86419_2359_1_689 P) (Nat.mul (nat_lit 193545) ec86419_2359_1_234) (Nat.mul (nat_lit 64) ec86419_2359_1_329) (ec86419_2359_1_1144 P ec86419_2359_1_114 ec86419_2359_1_234 (nat_lit 193545) (ec86419_2359_1_1125 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 774692)) (ec86419_2359_1_1354 P))) (ec86419_2359_1_1145 P (ec86419_2359_1_669 P) ec86419_2359_1_329 (nat_lit 64) (ec86419_2359_1_1123 P ec86419_2359_1_33 (ec86419_2359_1_669 P) ec86419_2359_1_340 (ec86419_2359_1_1319 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec86419_2359_1_1676 P)

theorem ec86419_2359_1_1689 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec86419_2359_1_185 (ec86419_2359_1_570 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 106119299584) ec86419_2359_1_132 (ec86419_2359_1_1052 P) (Nat.add ec86419_2359_1_732 ec86419_2359_1_846) ec86419_2359_1_185 (ec86419_2359_1_570 P) (Nat.mul (nat_lit 206150144) ec86419_2359_1_306) (ec86419_2359_1_184 ec86419_2359_1_23) (ec86419_2359_1_1172 P (nat_lit 206150144) (ec86419_2359_1_1365 P)) (ec86419_2359_1_1083 P ec86419_2359_1_23 (ec86419_2359_1_570 P) ec86419_2359_1_352 (ec86419_2359_1_1302 P)) (nat_lit 127) (@Eq.refl.{1} Bool Bool.true) (ec86419_2359_1_1681 P)

theorem ec86419_2359_1_1690 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec86419_2359_1_210 (ec86419_2359_1_568 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 50753437952) ec86419_2359_1_165 (ec86419_2359_1_1055 P) (Nat.add ec86419_2359_1_733 ec86419_2359_1_844) ec86419_2359_1_210 (ec86419_2359_1_568 P) (Nat.mul (nat_lit 197141504) ec86419_2359_1_251) (ec86419_2359_1_198 ec86419_2359_1_48) (ec86419_2359_1_1170 P (nat_lit 197141504) (ec86419_2359_1_1370 P)) (ec86419_2359_1_1084 P ec86419_2359_1_48 (ec86419_2359_1_568 P) ec86419_2359_1_397 (ec86419_2359_1_1300 P)) (nat_lit 63) (@Eq.refl.{1} Bool Bool.true) (ec86419_2359_1_1682 P)

theorem ec86419_2359_1_1695 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1093 P) (Nat.add ec86419_2359_1_346 ec86419_2359_1_448) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_1093 P) ec86419_2359_1_185 (ec86419_2359_1_570 P) ec86419_2359_1_346 ec86419_2359_1_448 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_1093 P) ec86419_2359_1_114 ec86419_2359_1_273 (nat_lit 206150144) (ec86419_2359_1_1106 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 824600584)) (ec86419_2359_1_1352 P))) (ec86419_2359_1_1100 P ec86419_2359_1_69 (ec86419_2359_1_570 P) (ec86419_2359_1_814 P) (ec86419_2359_1_1097 P)) (ec86419_2359_1_1689 P)

theorem ec86419_2359_1_1696 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1178 P) (Nat.add ec86419_2359_1_470 ec86419_2359_1_544) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1187 P ec86419_2359_1_177 (ec86419_2359_1_689 P) ec86419_2359_1_470 ec86419_2359_1_544 (ec86419_2359_1_1190 P ec86419_2359_1_114 ec86419_2359_1_343 (nat_lit 193545) (ec86419_2359_1_1181 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7910760)) (ec86419_2359_1_1418 P))) (ec86419_2359_1_1186 P (ec86419_2359_1_669 P) ec86419_2359_1_517 (nat_lit 64) (ec86419_2359_1_1179 P ec86419_2359_1_72 (ec86419_2359_1_669 P) ec86419_2359_1_633 (ec86419_2359_1_1339 P))) (ec86419_2359_1_1686 P)

theorem ec86419_2359_1_1697 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1103 P) (Nat.add ec86419_2359_1_342 ec86419_2359_1_364) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_1103 P) ec86419_2359_1_210 (ec86419_2359_1_568 P) ec86419_2359_1_342 ec86419_2359_1_364 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_1103 P) ec86419_2359_1_114 ec86419_2359_1_304 (nat_lit 197141504) (ec86419_2359_1_1099 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 788566024)) (ec86419_2359_1_1350 P))) (ec86419_2359_1_1105 P ec86419_2359_1_21 (ec86419_2359_1_568 P) ec86419_2359_1_404 (ec86419_2359_1_1314 P)) (ec86419_2359_1_1690 P)

theorem ec86419_2359_1_1698 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1093 P) ec86419_2359_1_638 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1093 P) (Nat.add ec86419_2359_1_655 ec86419_2359_1_638) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_1093 P) ec86419_2359_1_655 ec86419_2359_1_638 Bool.true Bool.false (ec86419_2359_1_1695 P)

theorem ec86419_2359_1_1700 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1178 P) (Nat.mul (Nat.succ (nat_lit 9)) ec86419_2359_1_745) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1189 P ec86419_2359_1_745 Bool.true (nat_lit 9) (ec86419_2359_1_1696 P)

theorem ec86419_2359_1_1701 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1103 P) ec86419_2359_1_650 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1103 P) (Nat.add ec86419_2359_1_619 ec86419_2359_1_650) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_1103 P) ec86419_2359_1_619 ec86419_2359_1_650 Bool.true Bool.false (ec86419_2359_1_1697 P)

theorem ec86419_2359_1_1702 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1178 P) ec86419_2359_1_521 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1178 P) (Nat.add ec86419_2359_1_759 ec86419_2359_1_521) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1188 P ec86419_2359_1_759 ec86419_2359_1_521 Bool.true Bool.true (ec86419_2359_1_1700 P)

theorem ec86419_2359_1_1704 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1093 P) (Nat.add ec86419_2359_1_655 ec86419_2359_1_638) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1698 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec86419_2359_1_1093 P) (ec86419_2359_1_599 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_2359_1_570 P)) ec86419_2359_1_382 ec86419_2359_1_446 (ec86419_2359_1_1106 P ec86419_2359_1_14 (ec86419_2359_1_599 P) ec86419_2359_1_319 (ec86419_2359_1_1315 P)) (ec86419_2359_1_1106 P ec86419_2359_1_69 (ec86419_2359_1_570 P) (ec86419_2359_1_814 P) (ec86419_2359_1_1097 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec86419_2359_1_570 P)))

theorem ec86419_2359_1_1705 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1103 P) (Nat.add ec86419_2359_1_619 ec86419_2359_1_650) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1701 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec86419_2359_1_1103 P) (ec86419_2359_1_606 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_2359_1_568 P)) ec86419_2359_1_436 ec86419_2359_1_374 (ec86419_2359_1_1099 P ec86419_2359_1_87 (ec86419_2359_1_606 P) (ec86419_2359_1_783 P) (ec86419_2359_1_1110 P)) (ec86419_2359_1_1099 P ec86419_2359_1_21 (ec86419_2359_1_568 P) ec86419_2359_1_404 (ec86419_2359_1_1314 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec86419_2359_1_568 P)))

theorem ec86419_2359_1_1707 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1178 P) (Nat.add ec86419_2359_1_759 ec86419_2359_1_521) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1702 P (ec86419_2359_1_1189 P ec86419_2359_1_478 Bool.true (nat_lit 1906777) (ec86419_2359_1_1187 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_2359_1_114 (nat_lit 0) ec86419_2359_1_371 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec86419_2359_1_1178 P)) (ec86419_2359_1_1424 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec86419_2359_1_1708 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec86419_2359_1_606 P) ec86419_2359_1_308 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 788566024) ec86419_2359_1_157 (ec86419_2359_1_1062 P) (Nat.add ec86419_2359_1_619 ec86419_2359_1_650) (ec86419_2359_1_606 P) ec86419_2359_1_308 (ec86419_2359_1_202 ec86419_2359_1_87) ec86419_2359_1_365 (ec86419_2359_1_1105 P ec86419_2359_1_87 (ec86419_2359_1_606 P) (ec86419_2359_1_783 P) (ec86419_2359_1_1110 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec86419_2359_1_1103 P) ec86419_2359_1_210 ec86419_2359_1_365 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec86419_2359_1_1103 P) ec86419_2359_1_114 ec86419_2359_1_290 (nat_lit 197141504) (ec86419_2359_1_1105 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 788566024)) (ec86419_2359_1_1350 P)))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec86419_2359_1_1705 P)

theorem ec86419_2359_1_1709 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec86419_2359_1_599 P) ec86419_2359_1_255 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 824600584) ec86419_2359_1_171 (ec86419_2359_1_1063 P) (Nat.add ec86419_2359_1_655 ec86419_2359_1_638) (ec86419_2359_1_599 P) ec86419_2359_1_255 (ec86419_2359_1_191 ec86419_2359_1_14) ec86419_2359_1_334 (ec86419_2359_1_1100 P ec86419_2359_1_14 (ec86419_2359_1_599 P) ec86419_2359_1_319 (ec86419_2359_1_1315 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec86419_2359_1_1093 P) ec86419_2359_1_185 ec86419_2359_1_334 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec86419_2359_1_1093 P) ec86419_2359_1_114 ec86419_2359_1_250 (nat_lit 206150144) (ec86419_2359_1_1100 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 824600584)) (ec86419_2359_1_1352 P)))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec86419_2359_1_1704 P)

theorem ec86419_2359_1_1712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_893 P) (Nat.add ec86419_2359_1_300 ec86419_2359_1_249) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_908 P (ec86419_2359_1_606 P) ec86419_2359_1_308 ec86419_2359_1_300 ec86419_2359_1_249 (ec86419_2359_1_898 P ec86419_2359_1_2 (ec86419_2359_1_606 P) ec86419_2359_1_407 (ec86419_2359_1_899 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_893 P) ec86419_2359_1_114 ec86419_2359_1_143 (nat_lit 197141504) (ec86419_2359_1_898 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 788566020)) (ec86419_2359_1_1233 P))) (ec86419_2359_1_1708 P)

theorem ec86419_2359_1_1713 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_889 P) (Nat.add ec86419_2359_1_235 ec86419_2359_1_274) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_903 P (ec86419_2359_1_599 P) ec86419_2359_1_255 ec86419_2359_1_235 ec86419_2359_1_274 (ec86419_2359_1_888 P ec86419_2359_1_30 (ec86419_2359_1_599 P) ec86419_2359_1_413 (ec86419_2359_1_895 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_889 P) ec86419_2359_1_114 ec86419_2359_1_155 (nat_lit 206150144) (ec86419_2359_1_888 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 824600580)) (ec86419_2359_1_1234 P))) (ec86419_2359_1_1709 P)

theorem ec86419_2359_1_1716 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_893 P) ec86419_2359_1_422 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_893 P) (Nat.add ec86419_2359_1_551 ec86419_2359_1_422) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_893 P) ec86419_2359_1_551 ec86419_2359_1_422 Bool.true Bool.true (ec86419_2359_1_1712 P)

theorem ec86419_2359_1_1717 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_889 P) ec86419_2359_1_415 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_889 P) (Nat.add ec86419_2359_1_554 ec86419_2359_1_415) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_889 P) ec86419_2359_1_554 ec86419_2359_1_415 Bool.true Bool.true (ec86419_2359_1_1713 P)

theorem ec86419_2359_1_1719 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_893 P) (Nat.add ec86419_2359_1_551 ec86419_2359_1_422) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1716 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_2359_1_893 P) ec86419_2359_1_252 Bool.true (nat_lit 197141503) (ec86419_2359_1_908 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_2359_1_114 (nat_lit 0) ec86419_2359_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec86419_2359_1_893 P)) (ec86419_2359_1_897 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 788566020)) (ec86419_2359_1_1233 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec86419_2359_1_1720 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_889 P) (Nat.add ec86419_2359_1_554 ec86419_2359_1_415) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1717 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_2359_1_889 P) ec86419_2359_1_248 Bool.true (nat_lit 206150143) (ec86419_2359_1_903 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_2359_1_114 (nat_lit 0) ec86419_2359_1_170 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec86419_2359_1_889 P)) (ec86419_2359_1_887 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 824600580)) (ec86419_2359_1_1234 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec86419_2359_1_1722 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec86419_2359_1_630 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 788566020) ec86419_2359_1_90 (ec86419_2359_1_813 P) (Nat.add ec86419_2359_1_551 ec86419_2359_1_422) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec86419_2359_1_630 P) (nat_lit 0) ec86419_2359_1_257 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec86419_2359_1_893 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec86419_2359_1_893 P) (ec86419_2359_1_606 P) ec86419_2359_1_257 (ec86419_2359_1_897 P ec86419_2359_1_2 (ec86419_2359_1_606 P) ec86419_2359_1_407 (ec86419_2359_1_899 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec86419_2359_1_1719 P)

theorem ec86419_2359_1_1723 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec86419_2359_1_626 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 824600580) ec86419_2359_1_73 (ec86419_2359_1_809 P) (Nat.add ec86419_2359_1_554 ec86419_2359_1_415) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec86419_2359_1_626 P) (nat_lit 0) ec86419_2359_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec86419_2359_1_889 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec86419_2359_1_889 P) (ec86419_2359_1_599 P) ec86419_2359_1_228 (ec86419_2359_1_887 P ec86419_2359_1_30 (ec86419_2359_1_599 P) ec86419_2359_1_413 (ec86419_2359_1_895 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec86419_2359_1_1720 P)

theorem ec86419_2359_1_1724 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (ec86419_2359_1_606 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec86419_2359_1_114)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec86419_2359_1_606 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec86419_2359_1_114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_0 Bool.false (nat_lit 0) (nat_lit 64) (ec86419_2359_1_606 P) ec86419_2359_1_114 (ec86419_2359_1_1722 P)

theorem ec86419_2359_1_1725 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (ec86419_2359_1_599 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (ec86419_2359_1_606 P))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec86419_2359_1_599 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) (ec86419_2359_1_606 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_119 (ec86419_2359_1_599 P) (ec86419_2359_1_606 P) (ec86419_2359_1_1723 P)

theorem ec86419_2359_1_1726 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec86419_2359_1_749 (ec86419_2359_1_669 P) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec86419_2359_1_630 P) ec86419_2359_1_196 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec86419_2359_1_630 P) ec86419_2359_1_196) (ec86419_2359_1_669 P) ec86419_2359_1_749 (ec86419_2359_1_1724 P)

theorem ec86419_2359_1_1727 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec86419_2359_1_926 P) (ec86419_2359_1_668 P) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec86419_2359_1_626 P) (ec86419_2359_1_674 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec86419_2359_1_626 P) (ec86419_2359_1_674 P)) (ec86419_2359_1_668 P) (ec86419_2359_1_926 P) (ec86419_2359_1_1725 P)

theorem ec86419_2359_1_1729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1178 P) (Nat.add ec86419_2359_1_959 ec86419_2359_1_935) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1188 P ec86419_2359_1_959 ec86419_2359_1_935 Bool.true Bool.true (ec86419_2359_1_1188 P ec86419_2359_1_545 ec86419_2359_1_781 Bool.false Bool.true (ec86419_2359_1_1189 P ec86419_2359_1_494 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec86419_2359_1_1178 P) ec86419_2359_1_216 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_2359_1_453 (nat_lit 0) (ec86419_2359_1_1181 P ec86419_2359_1_13 ec86419_2359_1_216 ec86419_2359_1_337 (ec86419_2359_1_1381 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec86419_2359_1_1178 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec86419_2359_1_216 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec86419_2359_1_1189 P ec86419_2359_1_755 Bool.true (nat_lit 4095) (ec86419_2359_1_1187 P ec86419_2359_1_610 ec86419_2359_1_186 ec86419_2359_1_555 ec86419_2359_1_459 (ec86419_2359_1_1190 P ec86419_2359_1_577 ec86419_2359_1_529 (nat_lit 10) (ec86419_2359_1_1181 P ec86419_2359_1_169 ec86419_2359_1_577 (ec86419_2359_1_967 P) (ec86419_2359_1_1185 P))) (ec86419_2359_1_1186 P ec86419_2359_1_114 ec86419_2359_1_371 (nat_lit 7) (ec86419_2359_1_1424 P)) ec86419_2359_1_1431))) (ec86419_2359_1_1707 P)

theorem ec86419_2359_1_1734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec86419_2359_1_749 (ec86419_2359_1_669 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 7910760) ec86419_2359_1_253 (ec86419_2359_1_1162 P) (Nat.add ec86419_2359_1_959 ec86419_2359_1_935) ec86419_2359_1_749 (ec86419_2359_1_669 P) (Nat.add ec86419_2359_1_431 ec86419_2359_1_547) (ec86419_2359_1_317 ec86419_2359_1_72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec86419_2359_1_1178 P) ec86419_2359_1_216 ec86419_2359_1_604 ec86419_2359_1_431 ec86419_2359_1_547 (ec86419_2359_1_1179 P ec86419_2359_1_13 ec86419_2359_1_216 ec86419_2359_1_337 (ec86419_2359_1_1381 P)) (ec86419_2359_1_1186 P ec86419_2359_1_577 ec86419_2359_1_541 (nat_lit 64) (ec86419_2359_1_1179 P ec86419_2359_1_169 ec86419_2359_1_577 (ec86419_2359_1_967 P) (ec86419_2359_1_1185 P)))) (ec86419_2359_1_1181 P ec86419_2359_1_72 (ec86419_2359_1_669 P) ec86419_2359_1_633 (ec86419_2359_1_1339 P)) (nat_lit 639) (@Eq.refl.{1} Bool Bool.true) (ec86419_2359_1_1729 P)

theorem ec86419_2359_1_1761 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec86419_2359_1_630 P) ec86419_2359_1_196 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1726 P (ec86419_2359_1_1734 P)

theorem ec86419_2359_1_1762 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec86419_2359_1_196 (ec86419_2359_1_630 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec86419_2359_1_630 P) ec86419_2359_1_196 (ec86419_2359_1_1761 P)

theorem ec86419_2359_1_1768 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1305 P v) (Nat.add ec86419_2359_1_550 ec86419_2359_1_698) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1312 P v ec86419_2359_1_196 (ec86419_2359_1_630 P) ec86419_2359_1_550 ec86419_2359_1_698 (ec86419_2359_1_1310 P v ec86419_2359_1_114 ec86419_2359_1_525 (nat_lit 18446744073709551616) (ec86419_2359_1_1306 P v (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1881567895518374264937200)) (ec86419_2359_1_1451 P v))) (ec86419_2359_1_1429 P v) (ec86419_2359_1_1762 P)

theorem ec86419_2359_1_1769 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1305 P v) (Nat.mul (Nat.succ (nat_lit 25499)) ec86419_2359_1_900) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1313 P v ec86419_2359_1_900 Bool.true (nat_lit 25499) (ec86419_2359_1_1768 P v)

theorem ec86419_2359_1_1772 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1305 P v) (Nat.add ec86419_2359_1_969 ec86419_2359_1_929) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1311 P v ec86419_2359_1_969 ec86419_2359_1_929 Bool.false Bool.true (ec86419_2359_1_1313 P v ec86419_2359_1_947 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec86419_2359_1_1305 P v) (ec86419_2359_1_606 P) (ec86419_2359_1_673 P) ec86419_2359_1_698 ec86419_2359_1_647 (ec86419_2359_1_1429 P v) (ec86419_2359_1_1307 P v ec86419_2359_1_280 (ec86419_2359_1_673 P) (ec86419_2359_1_1202 P) (ec86419_2359_1_1428 P v)) (ec86419_2359_1_637 P))) (ec86419_2359_1_1769 P v)

theorem ec86419_2359_1_1773 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1305 P v) ec86419_2359_1_1240 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1305 P v) (Nat.add ec86419_2359_1_1214 ec86419_2359_1_1240) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1311 P v ec86419_2359_1_1214 ec86419_2359_1_1240 Bool.true Bool.true (ec86419_2359_1_1772 P v)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


