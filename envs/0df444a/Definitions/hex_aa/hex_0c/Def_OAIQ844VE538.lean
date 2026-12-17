-- Prove2me | Definitions.hex_aa.hex_0c.Def_OAIQ844VE538
-- name    : OAIQ844VE538
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T05:23:00.077552+00:00
-- url     : https://prove2.me/theorems/aa0c7d16-922d-56a5-b121-9d2741578855
-- title:
--   Definitions bundle OAIQ844VE538 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 432 declarations of OpenAI's Lean: 217 definitions and 215 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1024`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1038`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1039`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1040`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1041`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1051`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1053`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1064`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1072`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1077`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1079`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1083`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1087`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1089`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1091`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1099`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1110`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1146`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1151`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1156`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1161`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1163`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1164`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1169`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1172`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1174`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1175`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1177`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1180`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1184`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1189` and 177 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ElementaryTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ElementaryTransport.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE495`, `OAIQ844VE520` and `OAIQ844VE523` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE553` and `OAIQ844VE554`.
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
import Definitions.hex_b4.hex_26.Def_OAIQ844VE495
import Definitions.hex_6f.hex_7b.Def_OAIQ844VE520
import Definitions.hex_e6.hex_72.Def_OAIQ844VE523

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ElementaryTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

lemma small_shift (t : ℤ) {i : Label P} (hi : i ≠ P.star) :
    |(shift t i : ℝ)| ≤ exp (span P 385) := by
  rw [shift, ite_eq_right hi]
  exact small_mod P hi t

@[reducible] noncomputable def ec82752_1634_1_121 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_88

@[reducible] noncomputable def ec82752_1634_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_88

@[reducible] noncomputable def ec82752_1634_1_133 :
    Nat :=
  ec82752_1634_1_121 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_153 :
    Nat :=
  ec82752_1634_1_126 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_223 :
    Nat :=
  Nat.mul (nat_lit 3) ec82752_1634_1_153

@[reducible] noncomputable def ec82752_1634_1_224 :
    Nat :=
  ec82752_1634_1_121 ec82752_1634_1_36

@[reducible] noncomputable def ec82752_1634_1_227 :
    Nat :=
  Nat.add (nat_lit 0) ec82752_1634_1_133

@[reducible] noncomputable def ec82752_1634_1_325 :
    Nat :=
  ec82752_1634_1_35 ec82752_1634_1_227

@[reducible] noncomputable def ec82752_1634_1_430 :
    Nat :=
  Nat.add ec82752_1634_1_223 ec82752_1634_1_224

@[reducible] noncomputable def ec82752_1634_1_495 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_486

@[reducible] noncomputable def ec82752_1634_1_498 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_486

@[reducible] noncomputable def ec82752_1634_1_508 :
    Nat :=
  ec82752_1634_1_495 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_512 :
    Nat :=
  ec82752_1634_1_498 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_525 :
    Nat :=
  ec82752_1634_1_495 ec82752_1634_1_8

@[reducible] noncomputable def ec82752_1634_1_527 :
    Nat :=
  Nat.add (nat_lit 0) ec82752_1634_1_508

@[reducible] noncomputable def ec82752_1634_1_529 :
    Nat :=
  ec82752_1634_1_498 ec82752_1634_1_8

@[reducible] noncomputable def ec82752_1634_1_540 :
    Nat :=
  Nat.mul (nat_lit 70) ec82752_1634_1_508

@[reducible] noncomputable def ec82752_1634_1_542 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec82752_1634_1_512

@[reducible] noncomputable def ec82752_1634_1_571 :
    Nat :=
  ec82752_1634_1_498 ec82752_1634_1_109

@[reducible] noncomputable def ec82752_1634_1_572 :
    Nat :=
  ec82752_1634_1_495 ec82752_1634_1_109

theorem ec82752_1634_1_579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec82752_1634_1_552 P))) (ec82752_1634_1_552 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec82752_1634_1_552 P)).2

@[reducible] noncomputable def ec82752_1634_1_583 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3689348814741910323129)) ec82752_1634_1_527

@[reducible] noncomputable def ec82752_1634_1_615 :
    Nat :=
  ec82752_1634_1_498 ec82752_1634_1_138

@[reducible] noncomputable def ec82752_1634_1_616 :
    Nat :=
  ec82752_1634_1_495 ec82752_1634_1_138

@[reducible] noncomputable def ec82752_1634_1_624 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_592

@[reducible] noncomputable def ec82752_1634_1_628 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_592

@[reducible] noncomputable def ec82752_1634_1_638 :
    Nat :=
  ec82752_1634_1_498 ec82752_1634_1_193

@[reducible] noncomputable def ec82752_1634_1_639 :
    Nat :=
  Nat.mul (nat_lit 1) ec82752_1634_1_616

@[reducible] noncomputable def ec82752_1634_1_642 :
    Nat :=
  ec82752_1634_1_495 ec82752_1634_1_193

@[reducible] noncomputable def ec82752_1634_1_643 :
    Nat :=
  ec82752_1634_1_624 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_645 :
    Nat :=
  ec82752_1634_1_628 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_654 :
    Nat :=
  Nat.mul (nat_lit 100) ec82752_1634_1_615

@[reducible] noncomputable def ec82752_1634_1_663 :
    Nat :=
  ec82752_1634_1_628 ec82752_1634_1_6

@[reducible] noncomputable def ec82752_1634_1_672 :
    Nat :=
  Nat.mul (nat_lit 70) ec82752_1634_1_645

@[reducible] noncomputable def ec82752_1634_1_675 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec82752_1634_1_643

@[reducible] noncomputable def ec82752_1634_1_677 :
    Nat :=
  ec82752_1634_1_624 ec82752_1634_1_6

@[reducible] noncomputable def ec82752_1634_1_678 :
    Nat :=
  Nat.add (nat_lit 0) ec82752_1634_1_645

@[reducible] noncomputable def ec82752_1634_1_679 :
    Nat :=
  ec82752_1634_1_498 ec82752_1634_1_258

@[reducible] noncomputable def ec82752_1634_1_681 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec82752_1634_1_645

@[reducible] noncomputable def ec82752_1634_1_683 :
    Nat :=
  ec82752_1634_1_495 ec82752_1634_1_258

@[reducible] noncomputable def ec82752_1634_1_696 :
    Nat :=
  ec82752_1634_1_495 ec82752_1634_1_364

@[reducible] noncomputable def ec82752_1634_1_697 :
    Nat :=
  ec82752_1634_1_624 ec82752_1634_1_86

@[reducible] noncomputable def ec82752_1634_1_700 :
    Nat :=
  ec82752_1634_1_628 ec82752_1634_1_86

@[reducible] noncomputable def ec82752_1634_1_708 :
    Nat :=
  ec82752_1634_1_498 ec82752_1634_1_364

@[reducible] noncomputable def ec82752_1634_1_716 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 581311980361694438657412300729)) ec82752_1634_1_678

@[reducible] noncomputable def ec82752_1634_1_719 :
    Nat :=
  Nat.mul (nat_lit 100) ec82752_1634_1_697

@[reducible] noncomputable def ec82752_1634_1_722 :
    Nat :=
  ec82752_1634_1_628 ec82752_1634_1_140

@[reducible] noncomputable def ec82752_1634_1_726 :
    Nat :=
  ec82752_1634_1_498 ec82752_1634_1_397

@[reducible] noncomputable def ec82752_1634_1_729 :
    Nat :=
  ec82752_1634_1_495 ec82752_1634_1_397

@[reducible] noncomputable def ec82752_1634_1_730 :
    Nat :=
  ec82752_1634_1_624 ec82752_1634_1_140

@[reducible] noncomputable def ec82752_1634_1_735 :
    Nat :=
  Nat.mul (nat_lit 1) ec82752_1634_1_700

@[reducible] noncomputable def ec82752_1634_1_748 :
    Nat :=
  ec82752_1634_1_628 ec82752_1634_1_199

@[reducible] noncomputable def ec82752_1634_1_750 :
    Nat :=
  ec82752_1634_1_495 ec82752_1634_1_419

theorem ec82752_1634_1_751 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_744 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_744 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec82752_1634_1_744

@[reducible] noncomputable def ec82752_1634_1_753 :
    Nat :=
  ec82752_1634_1_624 ec82752_1634_1_199

theorem ec82752_1634_1_756 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_744 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_744 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec82752_1634_1_744

theorem ec82752_1634_1_757 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_744 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_744 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec82752_1634_1_744

@[reducible] noncomputable def ec82752_1634_1_761 :
    Nat :=
  ec82752_1634_1_498 ec82752_1634_1_419

theorem ec82752_1634_1_775 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec82752_1634_1_759 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec82752_1634_1_759 P))) (ec82752_1634_1_759 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec82752_1634_1_759 P)

theorem ec82752_1634_1_776 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec82752_1634_1_759 P))) (ec82752_1634_1_759 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec82752_1634_1_775 P).2

theorem ec82752_1634_1_777 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec82752_1634_1_759 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec82752_1634_1_775 P).1

theorem ec82752_1634_1_778 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec82752_1634_1_764 P))) (ec82752_1634_1_764 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec82752_1634_1_764 P)).2

@[reducible] noncomputable def ec82752_1634_1_781 :
    Nat :=
  ec82752_1634_1_624 ec82752_1634_1_308

@[reducible] noncomputable def ec82752_1634_1_787 :
    Nat :=
  ec82752_1634_1_495 ec82752_1634_1_434

@[reducible] noncomputable def ec82752_1634_1_790 :
    Nat :=
  ec82752_1634_1_498 ec82752_1634_1_434

@[reducible] noncomputable def ec82752_1634_1_793 :
    Nat :=
  Nat.mul (nat_lit 65536) ec82752_1634_1_753

@[reducible] noncomputable def ec82752_1634_1_796 :
    Nat :=
  ec82752_1634_1_628 ec82752_1634_1_308

@[reducible] noncomputable def ec82752_1634_1_822 :
    Nat :=
  ec82752_1634_1_624 ec82752_1634_1_349

@[reducible] noncomputable def ec82752_1634_1_824 :
    Nat :=
  ec82752_1634_1_498 ec82752_1634_1_458

theorem ec82752_1634_1_826 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_805 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_805 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec82752_1634_1_805 P)

@[reducible] noncomputable def ec82752_1634_1_827 :
    Nat :=
  Nat.mul (nat_lit 383) ec82752_1634_1_787

theorem ec82752_1634_1_832 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_805 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_805 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec82752_1634_1_805 P)

@[reducible] noncomputable def ec82752_1634_1_833 :
    Nat :=
  Nat.mul (nat_lit 385) ec82752_1634_1_790

@[reducible] noncomputable def ec82752_1634_1_836 :
    Nat :=
  ec82752_1634_1_628 ec82752_1634_1_349

@[reducible] noncomputable def ec82752_1634_1_843 :
    Nat :=
  ec82752_1634_1_495 ec82752_1634_1_458

@[reducible] noncomputable def ec82752_1634_1_847 :
    Nat :=
  ec82752_1634_1_624 ec82752_1634_1_388

@[reducible] noncomputable def ec82752_1634_1_850 :
    Nat :=
  ec82752_1634_1_628 ec82752_1634_1_388

theorem ec82752_1634_1_852 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec82752_1634_1_88 (ec82752_1634_1_737 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec82752_1634_1_88 (ec82752_1634_1_737 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_88 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec82752_1634_1_88 (ec82752_1634_1_737 P)

theorem ec82752_1634_1_855 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec82752_1634_1_88 (ec82752_1634_1_737 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec82752_1634_1_88 (ec82752_1634_1_737 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_88 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec82752_1634_1_88 (ec82752_1634_1_737 P)

theorem ec82752_1634_1_857 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec82752_1634_1_88 (ec82752_1634_1_737 P) ec82752_1634_1_88 (ec82752_1634_1_737 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec82752_1634_1_88 (ec82752_1634_1_737 P)

theorem ec82752_1634_1_867 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec82752_1634_1_774 P)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec82752_1634_1_774 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec82752_1634_1_774 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_119 (ec82752_1634_1_774 P)

@[reducible] noncomputable def ec82752_1634_1_874 :
    Nat :=
  Nat.mul (nat_lit 10000) ec82752_1634_1_847

@[reducible] noncomputable def ec82752_1634_1_875 :
    Nat :=
  Nat.mul (nat_lit 383) ec82752_1634_1_850

@[reducible] noncomputable def ec82752_1634_1_880 :
    Nat :=
  ec82752_1634_1_624 ec82752_1634_1_409

@[reducible] noncomputable def ec82752_1634_1_881 :
    Nat :=
  ec82752_1634_1_628 ec82752_1634_1_409

@[reducible] noncomputable def ec82752_1634_1_891 :
    Nat :=
  ec82752_1634_1_624 ec82752_1634_1_425

@[reducible] noncomputable def ec82752_1634_1_893 :
    Nat :=
  ec82752_1634_1_628 ec82752_1634_1_425

@[reducible] noncomputable def ec82752_1634_1_902 :
    Nat :=
  ec82752_1634_1_628 ec82752_1634_1_468

@[reducible] noncomputable def ec82752_1634_1_906 :
    Nat :=
  ec82752_1634_1_624 ec82752_1634_1_468

@[reducible] noncomputable def ec82752_1634_1_917 :
    Nat :=
  ec82752_1634_1_628 ec82752_1634_1_480

@[reducible] noncomputable def ec82752_1634_1_926 :
    Nat :=
  ec82752_1634_1_624 ec82752_1634_1_480

theorem ec82752_1634_1_930 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_912 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_912 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec82752_1634_1_912

theorem ec82752_1634_1_932 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_912 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_912 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec82752_1634_1_912

theorem ec82752_1634_1_934 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_912 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_912 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_912 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec82752_1634_1_912

theorem ec82752_1634_1_935 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_912 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_912 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec82752_1634_1_912

theorem ec82752_1634_1_937 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_912 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_912 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_912 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec82752_1634_1_912

@[reducible] noncomputable def ec82752_1634_1_942 :
    Nat :=
  ec82752_1634_1_628 ec82752_1634_1_518

@[reducible] noncomputable def ec82752_1634_1_951 :
    Nat :=
  ec82752_1634_1_624 ec82752_1634_1_518

theorem ec82752_1634_1_962 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_955 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_1634_1_955 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec82752_1634_1_955

theorem ec82752_1634_1_964 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_955 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_955 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec82752_1634_1_955

theorem ec82752_1634_1_969 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_955 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_955 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec82752_1634_1_955

@[reducible] noncomputable def ec82752_1634_1_973 :
    Nat :=
  ec82752_1634_1_624 ec82752_1634_1_530

@[reducible] noncomputable def ec82752_1634_1_975 :
    Nat :=
  ec82752_1634_1_628 ec82752_1634_1_530

@[reducible] noncomputable def ec82752_1634_1_985 :
    Nat :=
  Nat.add ec82752_1634_1_654 ec82752_1634_1_540

@[reducible] noncomputable def ec82752_1634_1_988 :
    Nat :=
  ec82752_1634_1_624 ec82752_1634_1_559

@[reducible] noncomputable def ec82752_1634_1_989 :
    Nat :=
  Nat.add ec82752_1634_1_525 ec82752_1634_1_639

theorem ec82752_1634_1_992 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec82752_1634_1_552 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 3) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec82752_1634_1_552 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec82752_1634_1_426 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 3)))

@[reducible] noncomputable def ec82752_1634_1_993 :
    Nat :=
  ec82752_1634_1_628 ec82752_1634_1_559

@[reducible] noncomputable def ec82752_1634_1_996 :
    Nat :=
  Nat.add ec82752_1634_1_572 ec82752_1634_1_642

theorem ec82752_1634_1_1007 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_999 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_999 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec82752_1634_1_999

theorem ec82752_1634_1_1010 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_999 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_1634_1_999 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec82752_1634_1_999

@[reducible] noncomputable def ec82752_1634_1_1024 :
    Nat :=
  Nat.add ec82752_1634_1_542 ec82752_1634_1_729

@[reducible] noncomputable def ec82752_1634_1_1038 :
    Nat :=
  ec82752_1634_1_57 ec82752_1634_1_1024

@[reducible] noncomputable def ec82752_1634_1_1039 :
    Nat :=
  Nat.add ec82752_1634_1_571 ec82752_1634_1_750

@[reducible] noncomputable def ec82752_1634_1_1040 :
    Nat :=
  Nat.add ec82752_1634_1_663 ec82752_1634_1_681

@[reducible] noncomputable def ec82752_1634_1_1041 :
    Nat :=
  Nat.add ec82752_1634_1_708 ec82752_1634_1_638

@[reducible] noncomputable def ec82752_1634_1_1051 :
    Nat :=
  ec82752_1634_1_7 ec82752_1634_1_1039

@[reducible] noncomputable def ec82752_1634_1_1053 :
    Nat :=
  Nat.add ec82752_1634_1_719 ec82752_1634_1_672

@[reducible] noncomputable def ec82752_1634_1_1064 :
    Nat :=
  Nat.add ec82752_1634_1_675 ec82752_1634_1_796

@[reducible] noncomputable def ec82752_1634_1_1072 :
    Nat :=
  ec82752_1634_1_21 ec82752_1634_1_1064

@[reducible] noncomputable def ec82752_1634_1_1077 :
    Nat :=
  Nat.add ec82752_1634_1_726 ec82752_1634_1_787

@[reducible] noncomputable def ec82752_1634_1_1079 :
    Nat :=
  Nat.add ec82752_1634_1_824 ec82752_1634_1_696

@[reducible] noncomputable def ec82752_1634_1_1083 :
    Nat :=
  Nat.add ec82752_1634_1_822 ec82752_1634_1_730

@[reducible] noncomputable def ec82752_1634_1_1087 :
    Nat :=
  ec82752_1634_1_57 ec82752_1634_1_1077

@[reducible] noncomputable def ec82752_1634_1_1089 :
    Nat :=
  ec82752_1634_1_7 ec82752_1634_1_1079

@[reducible] noncomputable def ec82752_1634_1_1091 :
    Nat :=
  Nat.add ec82752_1634_1_761 ec82752_1634_1_833

@[reducible] noncomputable def ec82752_1634_1_1099 :
    Nat :=
  ec82752_1634_1_7 ec82752_1634_1_1091

@[reducible] noncomputable def ec82752_1634_1_1105 :
    Nat :=
  Nat.add ec82752_1634_1_529 ec82752_1634_1_996

@[reducible] noncomputable def ec82752_1634_1_1109 :
    Nat :=
  Nat.add ec82752_1634_1_891 ec82752_1634_1_722

@[reducible] noncomputable def ec82752_1634_1_1110 :
    Nat :=
  Nat.add ec82752_1634_1_781 ec82752_1634_1_850

@[reducible] noncomputable def ec82752_1634_1_1111 :
    Nat :=
  Nat.add ec82752_1634_1_827 ec82752_1634_1_843

@[reducible] noncomputable def ec82752_1634_1_1117 :
    Nat :=
  ec82752_1634_1_7 ec82752_1634_1_1105

@[reducible] noncomputable def ec82752_1634_1_1127 :
    Nat :=
  ec82752_1634_1_21 ec82752_1634_1_1110

@[reducible] noncomputable def ec82752_1634_1_1128 :
    Nat :=
  ec82752_1634_1_7 ec82752_1634_1_1111

@[reducible] noncomputable def ec82752_1634_1_1130 :
    Nat :=
  ec82752_1634_1_9 ec82752_1634_1_1109

theorem ec82752_1634_1_1133 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1120 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1120 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec82752_1634_1_1120 P)

@[reducible] noncomputable def ec82752_1634_1_1137 :
    Nat :=
  Nat.add ec82752_1634_1_917 ec82752_1634_1_735

theorem ec82752_1634_1_1140 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1120 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1120 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec82752_1634_1_1120 P)

theorem ec82752_1634_1_1141 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1120 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1120 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec82752_1634_1_1120 P)

theorem ec82752_1634_1_1142 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1120 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1120 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1120 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec82752_1634_1_1120 P)

theorem ec82752_1634_1_1144 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1120 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1120 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1120 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec82752_1634_1_1120 P)

@[reducible] noncomputable def ec82752_1634_1_1146 :
    Nat :=
  Nat.add ec82752_1634_1_880 ec82752_1634_1_836

@[reducible] noncomputable def ec82752_1634_1_1150 :
    Nat :=
  Nat.add ec82752_1634_1_677 ec82752_1634_1_993

@[reducible] noncomputable def ec82752_1634_1_1151 :
    Nat :=
  Nat.add ec82752_1634_1_679 ec82752_1634_1_989

@[reducible] noncomputable def ec82752_1634_1_1156 :
    Nat :=
  ec82752_1634_1_9 ec82752_1634_1_1146

@[reducible] noncomputable def ec82752_1634_1_1161 :
    Nat :=
  Nat.add ec82752_1634_1_875 ec82752_1634_1_881

@[reducible] noncomputable def ec82752_1634_1_1163 :
    Nat :=
  ec82752_1634_1_7 ec82752_1634_1_1151

@[reducible] noncomputable def ec82752_1634_1_1164 :
    Nat :=
  ec82752_1634_1_7 ec82752_1634_1_1150

@[reducible] noncomputable def ec82752_1634_1_1169 :
    Nat :=
  ec82752_1634_1_9 ec82752_1634_1_1161

@[reducible] noncomputable def ec82752_1634_1_1172 :
    Nat :=
  Nat.add ec82752_1634_1_874 ec82752_1634_1_902

@[reducible] noncomputable def ec82752_1634_1_1174 :
    Nat :=
  Nat.add ec82752_1634_1_906 ec82752_1634_1_893

@[reducible] noncomputable def ec82752_1634_1_1175 :
    Nat :=
  ec82752_1634_1_9 ec82752_1634_1_1172

@[reducible] noncomputable def ec82752_1634_1_1177 :
    Nat :=
  Nat.add ec82752_1634_1_1041 ec82752_1634_1_683

@[reducible] noncomputable def ec82752_1634_1_1180 :
    Nat :=
  ec82752_1634_1_9 ec82752_1634_1_1174

@[reducible] noncomputable def ec82752_1634_1_1184 :
    Nat :=
  ec82752_1634_1_7 ec82752_1634_1_1177

@[reducible] noncomputable def ec82752_1634_1_1189 :
    Nat :=
  Nat.add ec82752_1634_1_926 ec82752_1634_1_942

@[reducible] noncomputable def ec82752_1634_1_1191 :
    Nat :=
  Nat.add ec82752_1634_1_793 ec82752_1634_1_1040

@[reducible] noncomputable def ec82752_1634_1_1195 :
    Nat :=
  ec82752_1634_1_7 ec82752_1634_1_1189

@[reducible] noncomputable def ec82752_1634_1_1196 :
    Nat :=
  Nat.add ec82752_1634_1_951 ec82752_1634_1_975

@[reducible] noncomputable def ec82752_1634_1_1200 :
    Nat :=
  ec82752_1634_1_50 ec82752_1634_1_1191

@[reducible] noncomputable def ec82752_1634_1_1204 :
    Nat :=
  ec82752_1634_1_7 ec82752_1634_1_1196

@[reducible] noncomputable def ec82752_1634_1_1217 :
    Nat :=
  Nat.add ec82752_1634_1_1083 ec82752_1634_1_748

@[reducible] noncomputable def ec82752_1634_1_1221 :
    Nat :=
  ec82752_1634_1_9 ec82752_1634_1_1217

@[reducible] noncomputable def ec82752_1634_1_1222 :
    Nat :=
  Nat.add ec82752_1634_1_1163 ec82752_1634_1_583

theorem ec82752_1634_1_1223 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec82752_1634_1_88 (ec82752_1634_1_737 P) ec82752_1634_1_36 (ec82752_1634_1_163 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec82752_1634_1_88 (ec82752_1634_1_737 P) ec82752_1634_1_36 (ec82752_1634_1_552 P) (ec82752_1634_1_163 P) (ec82752_1634_1_857 P)

@[reducible] noncomputable def ec82752_1634_1_1243 :
    Nat :=
  Nat.add ec82752_1634_1_988 ec82752_1634_1_1137

@[reducible] noncomputable def ec82752_1634_1_1245 :
    Nat :=
  ec82752_1634_1_7 ec82752_1634_1_1243

@[reducible] noncomputable def ec82752_1634_1_1250 :
    Nat :=
  Nat.add ec82752_1634_1_1087 ec82752_1634_1_1051

@[reducible] noncomputable def ec82752_1634_1_1257 :
    Nat :=
  Nat.add ec82752_1634_1_1053 ec82752_1634_1_1127

@[reducible] noncomputable def ec82752_1634_1_1264 :
    Nat :=
  Nat.add ec82752_1634_1_1184 ec82752_1634_1_1038

@[reducible] noncomputable def ec82752_1634_1_1269 :
    Nat :=
  Nat.add ec82752_1634_1_1099 ec82752_1634_1_1128

@[reducible] noncomputable def ec82752_1634_1_1279 :
    Nat :=
  Nat.add ec82752_1634_1_1156 ec82752_1634_1_1169

@[reducible] noncomputable def ec82752_1634_1_1281 :
    Nat :=
  Nat.add ec82752_1634_1_1200 ec82752_1634_1_1072

@[reducible] noncomputable def ec82752_1634_1_1285 :
    Nat :=
  Nat.add ec82752_1634_1_1164 ec82752_1634_1_1175

@[reducible] noncomputable def ec82752_1634_1_1287 :
    Nat :=
  Nat.add ec82752_1634_1_716 ec82752_1634_1_1257

@[reducible] noncomputable def ec82752_1634_1_1292 :
    Nat :=
  Nat.add ec82752_1634_1_985 ec82752_1634_1_1250

@[reducible] noncomputable def ec82752_1634_1_1293 :
    Nat :=
  Nat.add ec82752_1634_1_1130 ec82752_1634_1_1221

@[reducible] noncomputable def ec82752_1634_1_1295 :
    Nat :=
  Nat.add ec82752_1634_1_1180 ec82752_1634_1_1204

@[reducible] noncomputable def ec82752_1634_1_1318 :
    Nat :=
  Nat.add ec82752_1634_1_1089 ec82752_1634_1_1269

@[reducible] noncomputable def ec82752_1634_1_1320 :
    Nat :=
  Nat.add ec82752_1634_1_1117 ec82752_1634_1_1264

@[reducible] noncomputable def ec82752_1634_1_1321 :
    Nat :=
  Nat.add ec82752_1634_1_1195 ec82752_1634_1_1245

@[reducible] noncomputable def ec82752_1634_1_1354 :
    Nat :=
  Nat.add ec82752_1634_1_1222 ec82752_1634_1_1292

@[reducible] noncomputable def ec82752_1634_1_1394 :
    Nat :=
  Nat.add ec82752_1634_1_1279 ec82752_1634_1_1293

@[reducible] noncomputable def ec82752_1634_1_1396 :
    Nat :=
  Nat.add ec82752_1634_1_1295 ec82752_1634_1_1285

theorem ec82752_1634_1_1397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14757395258967641450800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14757395258967641450800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14757395258967641450800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_486 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P)

theorem ec82752_1634_1_1398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14757395258967641450800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14757395258967641450800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14757395258967641450800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P)

theorem ec82752_1634_1_1399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14757395258967641450800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14757395258967641450800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14757395258967641450800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_486 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P)

theorem ec82752_1634_1_1400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P) ec82752_1634_1_486 (ec82752_1634_1_1393 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P)

theorem ec82752_1634_1_1403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec82752_1634_1_1401 P)

theorem ec82752_1634_1_1404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1401 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1401 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec82752_1634_1_1401 P)

theorem ec82752_1634_1_1405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1401 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1401 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec82752_1634_1_1401 P)

theorem ec82752_1634_1_1406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1401 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1401 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1401 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec82752_1634_1_1401 P)

theorem ec82752_1634_1_1407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1401 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1401 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec82752_1634_1_1401 P)

theorem ec82752_1634_1_1408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1401 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1401 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec82752_1634_1_1401 P)

theorem ec82752_1634_1_1409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1401 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1401 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec82752_1634_1_1401 P)

theorem ec82752_1634_1_1410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec82752_1634_1_1401 P)

theorem ec82752_1634_1_1411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1401 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1401 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec82752_1634_1_1401 P)

@[reducible] noncomputable def ec82752_1634_1_1416 :
    Nat :=
  Nat.add ec82752_1634_1_1281 ec82752_1634_1_1321

@[reducible] noncomputable def ec82752_1634_1_1435 :
    Nat :=
  Nat.add ec82752_1634_1_1318 ec82752_1634_1_1320

@[reducible] noncomputable def ec82752_1634_1_1441 :
    Nat :=
  Nat.add ec82752_1634_1_1287 ec82752_1634_1_1396

theorem ec82752_1634_1_1448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec82752_1634_1_1443 P C f A j)

theorem ec82752_1634_1_1449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec82752_1634_1_1443 P C f A j)

theorem ec82752_1634_1_1451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec82752_1634_1_1443 P C f A j)

theorem ec82752_1634_1_1453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1443 P C f A j) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec82752_1634_1_1443 P C f A j)

theorem ec82752_1634_1_1455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1443 P C f A j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec82752_1634_1_1443 P C f A j)

@[reducible] noncomputable def ec82752_1634_1_1464 :
    Nat :=
  Nat.add ec82752_1634_1_1394 ec82752_1634_1_1416

theorem ec82752_1634_1_1471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P) ec82752_1634_1_458 (ec82752_1634_1_1356 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1398 P ec82752_1634_1_458 (ec82752_1634_1_611 P) (ec82752_1634_1_1356 P) (ec82752_1634_1_1400 P)

theorem ec82752_1634_1_1485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_486 ec82752_1634_1_434) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1399 P ec82752_1634_1_434 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec82752_1634_1_1350 P) (ec82752_1634_1_1471 P)

theorem ec82752_1634_1_1486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P) ec82752_1634_1_434 (ec82752_1634_1_1350 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1398 P ec82752_1634_1_434 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec82752_1634_1_1350 P) (ec82752_1634_1_1471 P)

theorem ec82752_1634_1_1493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P) ec82752_1634_1_419 (ec82752_1634_1_1324 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1398 P ec82752_1634_1_419 (ec82752_1634_1_596 P) (ec82752_1634_1_1324 P) (ec82752_1634_1_1486 P)

theorem ec82752_1634_1_1500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P) ec82752_1634_1_397 (ec82752_1634_1_1308 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1398 P ec82752_1634_1_397 (ec82752_1634_1_447 P) (ec82752_1634_1_1308 P) (ec82752_1634_1_1493 P)

theorem ec82752_1634_1_1504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P) ec82752_1634_1_364 (ec82752_1634_1_1282 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1398 P ec82752_1634_1_364 (ec82752_1634_1_659 P) (ec82752_1634_1_1282 P) (ec82752_1634_1_1500 P)

theorem ec82752_1634_1_1510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P) ec82752_1634_1_258 (ec82752_1634_1_1229 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1398 P ec82752_1634_1_258 (ec82752_1634_1_788 P) (ec82752_1634_1_1229 P) (ec82752_1634_1_1504 P)

theorem ec82752_1634_1_1516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P) ec82752_1634_1_193 (ec82752_1634_1_1220 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1398 P ec82752_1634_1_193 (ec82752_1634_1_70 P) (ec82752_1634_1_1220 P) (ec82752_1634_1_1510 P)

theorem ec82752_1634_1_1520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P) ec82752_1634_1_138 (ec82752_1634_1_1166 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1398 P ec82752_1634_1_138 ec82752_1634_1_456 (ec82752_1634_1_1166 P) (ec82752_1634_1_1516 P)

theorem ec82752_1634_1_1527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P) ec82752_1634_1_109 (ec82752_1634_1_972 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1398 P ec82752_1634_1_109 (ec82752_1634_1_660 P) (ec82752_1634_1_972 P) (ec82752_1634_1_1520 P)

theorem ec82752_1634_1_1529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P) ec82752_1634_1_8 ec82752_1634_1_291 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1398 P ec82752_1634_1_8 (ec82752_1634_1_797 P) ec82752_1634_1_291 (ec82752_1634_1_1527 P)

theorem ec82752_1634_1_1532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14757395258967641450800) ec82752_1634_1_486 (ec82752_1634_1_1393 P)) ec82752_1634_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_486 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1399 P (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14757395258967641450800)) (ec82752_1634_1_1529 P)

theorem ec82752_1634_1_1542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec82752_1634_1_660 P) (ec82752_1634_1_596 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_571 ec82752_1634_1_750) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1408 P (ec82752_1634_1_660 P) (ec82752_1634_1_596 P) ec82752_1634_1_571 ec82752_1634_1_750 (ec82752_1634_1_1397 P ec82752_1634_1_109 (ec82752_1634_1_660 P) (ec82752_1634_1_972 P) (ec82752_1634_1_1520 P)) (ec82752_1634_1_1399 P ec82752_1634_1_419 (ec82752_1634_1_596 P) (ec82752_1634_1_1324 P) (ec82752_1634_1_1486 P))

theorem ec82752_1634_1_1551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1401 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_1634_1_659 P) (ec82752_1634_1_70 P))) (Nat.add ec82752_1634_1_708 ec82752_1634_1_638) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec82752_1634_1_1401 P) (ec82752_1634_1_659 P) (ec82752_1634_1_70 P) ec82752_1634_1_708 ec82752_1634_1_638 (ec82752_1634_1_1397 P ec82752_1634_1_364 (ec82752_1634_1_659 P) (ec82752_1634_1_1282 P) (ec82752_1634_1_1500 P)) (ec82752_1634_1_1397 P ec82752_1634_1_193 (ec82752_1634_1_70 P) (ec82752_1634_1_1220 P) (ec82752_1634_1_1510 P))

theorem ec82752_1634_1_1575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1401 P) (ec82752_1634_1_788 P) ec82752_1634_1_683 → @Eq.{1} Real (ec82752_1634_1_788 P) (ec82752_1634_1_733 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_1041 ec82752_1634_1_683) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1411 P (ec82752_1634_1_733 P) (ec82752_1634_1_788 P) ec82752_1634_1_1041 ec82752_1634_1_683 (ec82752_1634_1_1551 P)

theorem ec82752_1634_1_1609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_1634_1_165 (ec82752_1634_1_447 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_542 ec82752_1634_1_729) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1404 P ec82752_1634_1_165 (ec82752_1634_1_447 P) ec82752_1634_1_542 ec82752_1634_1_729 (ec82752_1634_1_1405 P ec82752_1634_1_124 ec82752_1634_1_512 (nat_lit 18446744073709551616) (ec82752_1634_1_1397 P (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14757395258967641450800)) (ec82752_1634_1_1529 P))) (ec82752_1634_1_1399 P ec82752_1634_1_397 (ec82752_1634_1_447 P) (ec82752_1634_1_1308 P) (ec82752_1634_1_1493 P))

theorem ec82752_1634_1_1613 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1401 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_1634_1_660 P) (ec82752_1634_1_70 P)) (Nat.add ec82752_1634_1_572 ec82752_1634_1_642) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1406 P (ec82752_1634_1_660 P) (ec82752_1634_1_70 P) ec82752_1634_1_572 ec82752_1634_1_642 (ec82752_1634_1_1399 P ec82752_1634_1_109 (ec82752_1634_1_660 P) (ec82752_1634_1_972 P) (ec82752_1634_1_1520 P)) (ec82752_1634_1_1399 P ec82752_1634_1_193 (ec82752_1634_1_70 P) (ec82752_1634_1_1220 P) (ec82752_1634_1_1510 P))

theorem ec82752_1634_1_1639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1401 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_1634_1_797 P) ec82752_1634_1_491) (Nat.add ec82752_1634_1_525 ec82752_1634_1_639) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1406 P (ec82752_1634_1_797 P) ec82752_1634_1_491 ec82752_1634_1_525 ec82752_1634_1_639 (ec82752_1634_1_1399 P ec82752_1634_1_8 (ec82752_1634_1_797 P) ec82752_1634_1_291 (ec82752_1634_1_1527 P)) (ec82752_1634_1_1409 P ec82752_1634_1_456 ec82752_1634_1_616 (nat_lit 1) (ec82752_1634_1_1399 P ec82752_1634_1_138 ec82752_1634_1_456 (ec82752_1634_1_1166 P) (ec82752_1634_1_1516 P)))

theorem ec82752_1634_1_1659 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_1634_1_477 ec82752_1634_1_189 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_654 ec82752_1634_1_540) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1404 P ec82752_1634_1_477 ec82752_1634_1_189 ec82752_1634_1_654 ec82752_1634_1_540 (ec82752_1634_1_1405 P ec82752_1634_1_456 ec82752_1634_1_615 (nat_lit 100) (ec82752_1634_1_1397 P ec82752_1634_1_138 ec82752_1634_1_456 (ec82752_1634_1_1166 P) (ec82752_1634_1_1516 P))) (ec82752_1634_1_1409 P ec82752_1634_1_124 ec82752_1634_1_508 (nat_lit 70) (ec82752_1634_1_1532 P))

theorem ec82752_1634_1_1660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_654 ec82752_1634_1_540) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1659 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec82752_1634_1_1669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) ec82752_1634_1_1250 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_985 ec82752_1634_1_1250) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1403 P ec82752_1634_1_985 ec82752_1634_1_1250 Bool.true Bool.false (ec82752_1634_1_1660 P)

theorem ec82752_1634_1_1671 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec82752_1634_1_788 P) (ec82752_1634_1_733 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_1041 ec82752_1634_1_683) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1575 P (ec82752_1634_1_1399 P ec82752_1634_1_258 (ec82752_1634_1_788 P) (ec82752_1634_1_1229 P) (ec82752_1634_1_1504 P))

theorem ec82752_1634_1_1721 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec82752_1634_1_788 P) (ec82752_1634_1_1027 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_679 ec82752_1634_1_989) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1407 P (ec82752_1634_1_788 P) (ec82752_1634_1_1027 P) ec82752_1634_1_679 ec82752_1634_1_989 (ec82752_1634_1_1397 P ec82752_1634_1_258 (ec82752_1634_1_788 P) (ec82752_1634_1_1229 P) (ec82752_1634_1_1504 P)) (ec82752_1634_1_1639 P)

theorem ec82752_1634_1_1729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec82752_1634_1_797 P) (ec82752_1634_1_720 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_529 ec82752_1634_1_996) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1408 P (ec82752_1634_1_797 P) (ec82752_1634_1_720 P) ec82752_1634_1_529 ec82752_1634_1_996 (ec82752_1634_1_1397 P ec82752_1634_1_8 (ec82752_1634_1_797 P) ec82752_1634_1_291 (ec82752_1634_1_1527 P)) (ec82752_1634_1_1613 P)

theorem ec82752_1634_1_1933 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i)

theorem ec82752_1634_1_1935 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2325247921446777754887061506400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2325247921446777754887061506400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2325247921446777754887061506400) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_592 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i)

theorem ec82752_1634_1_1936 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2325247921446777754887061506400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2325247921446777754887061506400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2325247921446777754887061506400) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) d t_1 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i)

theorem ec82752_1634_1_1937 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2325247921446777754887061506400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2325247921446777754887061506400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2325247921446777754887061506400) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_592 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i)

theorem ec82752_1634_1_1939 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec82752_1634_1_1938 P t i)

theorem ec82752_1634_1_1940 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1938 P t i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec82752_1634_1_1938 P t i)

theorem ec82752_1634_1_1941 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec82752_1634_1_1938 P t i)

theorem ec82752_1634_1_1942 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1938 P t i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1938 P t i) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1938 P t i) (Nat.add k l) (Bool.or s t_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec82752_1634_1_1938 P t i)

theorem ec82752_1634_1_1943 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec82752_1634_1_1938 P t i)

theorem ec82752_1634_1_1944 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1938 P t i) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec82752_1634_1_1938 P t i)

theorem ec82752_1634_1_1945 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1938 P t i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1938 P t i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec82752_1634_1_1938 P t i)

theorem ec82752_1634_1_1946 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1938 P t i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec82752_1634_1_1938 P t i)

theorem ec82752_1634_1_1947 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) ec82752_1634_1_124 ec82752_1634_1_645 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec82752_1634_1_124) (Nat.mul n ec82752_1634_1_645) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1941 P t i ec82752_1634_1_124 ec82752_1634_1_645

theorem ec82752_1634_1_1949 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i)

theorem ec82752_1634_1_1950 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_220 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i)

theorem ec82752_1634_1_1952 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i) d t_1 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i)

theorem ec82752_1634_1_1954 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_220 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i)

theorem ec82752_1634_1_1956 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1951 P C f A t j i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1951 P C f A t j i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1951 P C f A t j i) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec82752_1634_1_1951 P C f A t j i)

theorem ec82752_1634_1_1957 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1951 P C f A t j i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1951 P C f A t j i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec82752_1634_1_1951 P C f A t j i)

theorem ec82752_1634_1_1958 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1951 P C f A t j i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1951 P C f A t j i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec82752_1634_1_1951 P C f A t j i)

theorem ec82752_1634_1_1959 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1951 P C f A t j i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1951 P C f A t j i) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1951 P C f A t j i) (Nat.add k l) (Bool.or s t_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec82752_1634_1_1951 P C f A t j i)

theorem ec82752_1634_1_1968 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_559 (ec82752_1634_1_1928 P t i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1936 P t i ec82752_1634_1_559 (ec82752_1634_1_818 P) (ec82752_1634_1_1928 P t i) (ec82752_1634_1_1933 P t i)

theorem ec82752_1634_1_1969 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i) ec82752_1634_1_154 (ec82752_1634_1_1931 P C f A t j i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1952 P C f A t j i ec82752_1634_1_154 (ec82752_1634_1_1888 P t i) (ec82752_1634_1_1931 P C f A t j i) (ec82752_1634_1_1949 P C f A t j i)

theorem ec82752_1634_1_1972 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_530 (ec82752_1634_1_1916 P t i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1936 P t i ec82752_1634_1_530 (ec82752_1634_1_764 P) (ec82752_1634_1_1916 P t i) (ec82752_1634_1_1968 P t i)

theorem ec82752_1634_1_1974 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i) ec82752_1634_1_95 (ec82752_1634_1_1920 P C f A t j i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1952 P C f A t j i ec82752_1634_1_95 (ec82752_1634_1_1893 P C f A j) (ec82752_1634_1_1920 P C f A t j i) (ec82752_1634_1_1969 P C f A t j i)

theorem ec82752_1634_1_1976 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_518 (ec82752_1634_1_1909 P t i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1936 P t i ec82752_1634_1_518 (ec82752_1634_1_814 P) (ec82752_1634_1_1909 P t i) (ec82752_1634_1_1972 P t i)

theorem ec82752_1634_1_1986 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_480 (ec82752_1634_1_1368 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1936 P t i ec82752_1634_1_480 (ec82752_1634_1_1898 P t i) (ec82752_1634_1_1368 P) (ec82752_1634_1_1976 P t i)

theorem ec82752_1634_1_1987 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i) ec82752_1634_1_0 (ec82752_1634_1_859 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1952 P C f A t j i ec82752_1634_1_0 (ec82752_1634_1_1910 P C f A t j i) (ec82752_1634_1_859 P) (ec82752_1634_1_1974 P C f A t j i)

theorem ec82752_1634_1_1988 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_468 (ec82752_1634_1_1353 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1936 P t i ec82752_1634_1_468 (ec82752_1634_1_547 P) (ec82752_1634_1_1353 P) (ec82752_1634_1_1986 P t i)

theorem ec82752_1634_1_1989 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i)) (ec82752_1634_1_774 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_220 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1954 P C f A t j i (nat_lit 1) (ec82752_1634_1_774 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec82752_1634_1_1987 P C f A t j i)

theorem ec82752_1634_1_1992 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_425 (ec82752_1634_1_1329 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1936 P t i ec82752_1634_1_425 (ec82752_1634_1_617 P) (ec82752_1634_1_1329 P) (ec82752_1634_1_1988 P t i)

theorem ec82752_1634_1_1993 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_409 (ec82752_1634_1_1311 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1936 P t i ec82752_1634_1_409 (ec82752_1634_1_611 P) (ec82752_1634_1_1311 P) (ec82752_1634_1_1992 P t i)

theorem ec82752_1634_1_1994 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_388 (ec82752_1634_1_1297 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1936 P t i ec82752_1634_1_388 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec82752_1634_1_1297 P) (ec82752_1634_1_1993 P t i)

theorem ec82752_1634_1_1995 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_592 ec82752_1634_1_388) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1937 P t i ec82752_1634_1_388 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec82752_1634_1_1297 P) (ec82752_1634_1_1993 P t i)

theorem ec82752_1634_1_1996 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_349 (ec82752_1634_1_1267 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1936 P t i ec82752_1634_1_349 (ec82752_1634_1_659 P) (ec82752_1634_1_1267 P) (ec82752_1634_1_1994 P t i)

theorem ec82752_1634_1_1997 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_308 (ec82752_1634_1_1236 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1936 P t i ec82752_1634_1_308 (ec82752_1634_1_447 P) (ec82752_1634_1_1236 P) (ec82752_1634_1_1996 P t i)

theorem ec82752_1634_1_2000 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_199 (ec82752_1634_1_1159 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1936 P t i ec82752_1634_1_199 (ec82752_1634_1_788 P) (ec82752_1634_1_1159 P) (ec82752_1634_1_1997 P t i)

theorem ec82752_1634_1_2003 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_140 (ec82752_1634_1_1084 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1936 P t i ec82752_1634_1_140 (ec82752_1634_1_70 P) (ec82752_1634_1_1084 P) (ec82752_1634_1_2000 P t i)

theorem ec82752_1634_1_2004 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_86 (ec82752_1634_1_950 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1936 P t i ec82752_1634_1_86 ec82752_1634_1_456 (ec82752_1634_1_950 P) (ec82752_1634_1_2003 P t i)

theorem ec82752_1634_1_2005 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_6 ec82752_1634_1_285 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1936 P t i ec82752_1634_1_6 (ec82752_1634_1_759 P) ec82752_1634_1_285 (ec82752_1634_1_2004 P t i)

theorem ec82752_1634_1_2006 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i)) (ec82752_1634_1_759 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_592 ec82752_1634_1_6) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1937 P t i ec82752_1634_1_6 (ec82752_1634_1_759 P) ec82752_1634_1_285 (ec82752_1634_1_2004 P t i)

theorem ec82752_1634_1_2007 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i)) ec82752_1634_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_592 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1937 P t i (nat_lit 1) ec82752_1634_1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2325247921446777754887061506400)) (ec82752_1634_1_2005 P t i)

theorem ec82752_1634_1_2012 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2325247921446777754887061506400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2325247921446777754887061506400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2325247921446777754887061506400) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_592 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1935 P t i

theorem ec82752_1634_1_2013 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1938 P t i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1940 P t i

theorem ec82752_1634_1_2015 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_425 (ec82752_1634_1_1329 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1992 P t i

theorem ec82752_1634_1_2016 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1938 P t i) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1944 P t i

theorem ec82752_1634_1_2017 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_199 (ec82752_1634_1_1159 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_2000 P t i

theorem ec82752_1634_1_2018 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i)) (ec82752_1634_1_759 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_592 ec82752_1634_1_6) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_2006 P t i

theorem ec82752_1634_1_2020 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1939 P t i

theorem ec82752_1634_1_2022 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1938 P t i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1946 P t i

theorem ec82752_1634_1_2023 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2325247921446777754887061506400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2325247921446777754887061506400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2325247921446777754887061506400) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_592 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1937 P t i

theorem ec82752_1634_1_2024 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1941 P t i

theorem ec82752_1634_1_2025 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_592 ec82752_1634_1_388) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1995 P t i

theorem ec82752_1634_1_2026 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_140 (ec82752_1634_1_1084 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_2003 P t i

theorem ec82752_1634_1_2028 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) ec82752_1634_1_124 ec82752_1634_1_645 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec82752_1634_1_124) (Nat.mul n ec82752_1634_1_645) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1947 P t i

theorem ec82752_1634_1_2030 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1938 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1943 P t i

theorem ec82752_1634_1_2031 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1933 P t i

theorem ec82752_1634_1_2032 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i)) ec82752_1634_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_592 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_2007 P t i

theorem ec82752_1634_1_2033 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1938 P t i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1938 P t i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1945 P t i

theorem ec82752_1634_1_2034 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_518 (ec82752_1634_1_1909 P t i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1976 P t i

theorem ec82752_1634_1_2035 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_349 (ec82752_1634_1_1267 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1996 P t i

theorem ec82752_1634_1_2036 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_388 (ec82752_1634_1_1297 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1994 P t i

theorem ec82752_1634_1_2037 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_559 (ec82752_1634_1_1928 P t i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1968 P t i

theorem ec82752_1634_1_2038 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_308 (ec82752_1634_1_1236 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1997 P t i

theorem ec82752_1634_1_2040 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_480 (ec82752_1634_1_1368 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1986 P t i

theorem ec82752_1634_1_2041 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_530 (ec82752_1634_1_1916 P t i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1972 P t i

theorem ec82752_1634_1_2042 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2325247921446777754887061506400) ec82752_1634_1_592 (ec82752_1634_1_1932 P t i) ec82752_1634_1_468 (ec82752_1634_1_1353 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1988 P t i

theorem ec82752_1634_1_2043 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1938 P t i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1938 P t i) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1938 P t i) (Nat.add k l) (Bool.or s t_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (t : Int) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1942 P t i

theorem ec82752_1634_1_2050 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1951 P C f A t j i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1951 P C f A t j i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1951 P C f A t j i) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1956 P C f A t j i

theorem ec82752_1634_1_2052 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i) ec82752_1634_1_95 (ec82752_1634_1_1920 P C f A t j i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1974 P C f A t j i

theorem ec82752_1634_1_2053 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_220 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1954 P C f A t j i

theorem ec82752_1634_1_2055 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1951 P C f A t j i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1951 P C f A t j i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1957 P C f A t j i

theorem ec82752_1634_1_2056 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i) ec82752_1634_1_154 (ec82752_1634_1_1931 P C f A t j i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1969 P C f A t j i

theorem ec82752_1634_1_2057 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_220 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1950 P C f A t j i

theorem ec82752_1634_1_2058 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1951 P C f A t j i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1951 P C f A t j i) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1951 P C f A t j i) (Nat.add k l) (Bool.or s t_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1959 P C f A t j i

theorem ec82752_1634_1_2059 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1951 P C f A t j i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1951 P C f A t j i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1958 P C f A t j i

theorem ec82752_1634_1_2061 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1949 P C f A t j i

theorem ec82752_1634_1_2062 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i)) (ec82752_1634_1_774 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_220 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_1989 P C f A t j i

theorem ec82752_1634_1_2065 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i)) (ec82752_1634_1_774 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_220 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_2062 P C f A t j i

theorem ec82752_1634_1_2066 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i) ec82752_1634_1_95 (ec82752_1634_1_1920 P C f A t j i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_2052 P C f A t j i

theorem ec82752_1634_1_2068 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i) ec82752_1634_1_154 (ec82752_1634_1_1931 P C f A t j i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_2056 P C f A t j i

theorem ec82752_1634_1_2069 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_220 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_2057 P C f A t j i

theorem ec82752_1634_1_2070 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1951 P C f A t j i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1951 P C f A t j i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_2059 P C f A t j i

theorem ec82752_1634_1_2071 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1951 P C f A t j i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1951 P C f A t j i) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1951 P C f A t j i) (Nat.add k l) (Bool.or s t_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_2058 P C f A t j i

theorem ec82752_1634_1_2072 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1951 P C f A t j i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1951 P C f A t j i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1951 P C f A t j i) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_2050 P C f A t j i

theorem ec82752_1634_1_2074 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_2061 P C f A t j i

theorem ec82752_1634_1_2076 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1951 P C f A t j i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1951 P C f A t j i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_2055 P C f A t j i

theorem ec82752_1634_1_2077 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec82752_1634_1_220 (ec82752_1634_1_1948 P C f A t j i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_220 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (t : Int) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (i : Fin (ec82752_1634_1_4 P)) ↦ ec82752_1634_1_2053 P C f A t j i

theorem ec82752_2503_1_5 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1

theorem ec82752_2503_1_15 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

@[reducible] noncomputable def ec82752_2503_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_47

@[reducible] noncomputable def ec82752_2503_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_47

@[reducible] noncomputable def ec82752_2503_1_79 :
    Nat :=
  ec82752_2503_1_61 (nat_lit 1)

@[reducible] noncomputable def ec82752_2503_1_81 :
    Nat :=
  ec82752_2503_1_58 (nat_lit 1)

theorem ec82752_2503_1_85 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) {a₁ a₂ : Int} (f : Int → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing), @Eq.{1} Int a₁ a₂ → @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (f a₁) (f a₂) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @congrArg.{1, 1} Int (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing)

@[reducible] noncomputable def ec82752_2503_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_82

@[reducible] noncomputable def ec82752_2503_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_70

@[reducible] noncomputable def ec82752_2503_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_75

@[reducible] noncomputable def ec82752_2503_1_102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_82

@[reducible] noncomputable def ec82752_2503_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_70

@[reducible] noncomputable def ec82752_2503_1_104 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_75

@[reducible] noncomputable def ec82752_2503_1_110 :
    Nat :=
  Nat.mul (nat_lit 70) ec82752_2503_1_81

@[reducible] noncomputable def ec82752_2503_1_112 :
    Nat :=
  ec82752_2503_1_91 (nat_lit 1)

theorem ec82752_2503_1_114 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec82752_2503_1_82) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_2503_1_82 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_2503_1_82 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec82752_2503_1_82 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_2503_1_82 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec82752_2503_1_82

@[reducible] noncomputable def ec82752_2503_1_116 :
    Nat :=
  ec82752_2503_1_61 ec82752_2503_1_26

@[reducible] noncomputable def ec82752_2503_1_117 :
    Nat :=
  ec82752_2503_1_102 (nat_lit 1)

@[reducible] noncomputable def ec82752_2503_1_119 :
    Nat :=
  ec82752_2503_1_104 (nat_lit 1)

theorem ec82752_2503_1_120 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec82752_2503_1_82) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec82752_2503_1_82

@[reducible] noncomputable def ec82752_2503_1_121 :
    Nat :=
  ec82752_2503_1_97 (nat_lit 1)

theorem ec82752_2503_1_122 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec82752_2503_1_82) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_2503_1_82 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_82 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec82752_2503_1_82

@[reducible] noncomputable def ec82752_2503_1_125 :
    Nat :=
  ec82752_2503_1_103 (nat_lit 1)

theorem ec82752_2503_1_130 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec82752_2503_1_82), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 s ec82752_2503_1_82 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec82752_2503_1_82

theorem ec82752_2503_1_131 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec82752_2503_1_82) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_2503_1_82 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_82 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec82752_2503_1_82

@[reducible] noncomputable def ec82752_2503_1_133 :
    Nat :=
  ec82752_2503_1_58 ec82752_2503_1_26

@[reducible] noncomputable def ec82752_2503_1_134 :
    Nat :=
  ec82752_2503_1_100 (nat_lit 1)

@[reducible] noncomputable def ec82752_2503_1_145 :
    Nat :=
  ec82752_2503_1_97 ec82752_2503_1_14

@[reducible] noncomputable def ec82752_2503_1_146 :
    Nat :=
  ec82752_2503_1_100 ec82752_2503_1_1

@[reducible] noncomputable def ec82752_2503_1_147 :
    Nat :=
  ec82752_2503_1_104 ec82752_2503_1_1

@[reducible] noncomputable def ec82752_2503_1_151 :
    Nat :=
  Nat.mul (nat_lit 3519) ec82752_2503_1_117

@[reducible] noncomputable def ec82752_2503_1_152 :
    Nat :=
  Nat.mul (nat_lit 69) ec82752_2503_1_121

@[reducible] noncomputable def ec82752_2503_1_154 :
    Nat :=
  Nat.mul (nat_lit 3519) ec82752_2503_1_112

@[reducible] noncomputable def ec82752_2503_1_157 :
    Nat :=
  Nat.mul (nat_lit 100) ec82752_2503_1_116

@[reducible] noncomputable def ec82752_2503_1_161 :
    Nat :=
  Nat.mul (nat_lit 20493) ec82752_2503_1_119

@[reducible] noncomputable def ec82752_2503_1_168 :
    Nat :=
  ec82752_2503_1_91 ec82752_2503_1_0

@[reducible] noncomputable def ec82752_2503_1_169 :
    Nat :=
  ec82752_2503_1_103 ec82752_2503_1_14

@[reducible] noncomputable def ec82752_2503_1_171 :
    Nat :=
  ec82752_2503_1_102 ec82752_2503_1_0

@[reducible] noncomputable def ec82752_2503_1_177 :
    Nat → Nat :=
  Nat.add ec82752_2503_1_151

@[reducible] noncomputable def ec82752_2503_1_181 :
    Nat :=
  Nat.mul (nat_lit 100) ec82752_2503_1_169

@[reducible] noncomputable def ec82752_2503_1_182 :
    Nat :=
  ec82752_2503_1_102 ec82752_2503_1_43

@[reducible] noncomputable def ec82752_2503_1_183 :
    Nat :=
  ec82752_2503_1_97 ec82752_2503_1_38

@[reducible] noncomputable def ec82752_2503_1_184 :
    Nat :=
  Nat.mul (nat_lit 256) ec82752_2503_1_168

@[reducible] noncomputable def ec82752_2503_1_187 :
    Nat :=
  ec82752_2503_1_91 ec82752_2503_1_43

theorem ec82752_2503_1_192 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) {f_1 g : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P}, (∀ (x : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A), @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (f_1 x) (g x)) → @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) f_1 g :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) ↦ @funext.{1, 1} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) fun (x : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P

@[reducible] noncomputable def ec82752_2503_1_198 :
    Nat :=
  ec82752_2503_1_103 ec82752_2503_1_38

@[reducible] noncomputable def ec82752_2503_1_203 :
    Nat :=
  ec82752_2503_1_100 ec82752_2503_1_44

@[reducible] noncomputable def ec82752_2503_1_206 :
    Nat :=
  ec82752_2503_1_104 ec82752_2503_1_44

@[reducible] noncomputable def ec82752_2503_1_208 :
    Nat :=
  Nat.mul (nat_lit 3519) ec82752_2503_1_171

theorem ec82752_2503_1_211 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_2503_1_10 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec82752_2503_1_10 P) ec82752_2503_1_48)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec82752_2503_1_10 P) ec82752_2503_1_48)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec82752_2503_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec82752_2503_1_10 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_2503_1_10 P) → @LE.le.{0} Real Real.instLE (ec82752_2503_1_10 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec82752_2503_1_10 P) ec82752_2503_1_48) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec82752_2503_1_10 P) ec82752_2503_1_48 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec82752_2503_1_213 :
    Nat → Nat :=
  Nat.add ec82752_2503_1_182

@[reducible] noncomputable def ec82752_2503_1_218 :
    Nat :=
  Nat.mul (nat_lit 12800) ec82752_2503_1_203

@[reducible] noncomputable def ec82752_2503_1_220 :
    Nat :=
  Nat.mul (nat_lit 6) ec82752_2503_1_206

@[reducible] noncomputable def ec82752_2503_1_222 :
    Nat :=
  Nat.mul (nat_lit 256) ec82752_2503_1_187

@[reducible] noncomputable def ec82752_2503_1_267 :
    Nat :=
  ec82752_2503_1_213 ec82752_2503_1_112

@[reducible] noncomputable def ec82752_2503_1_271 :
    Nat :=
  Nat.add ec82752_2503_1_145 ec82752_2503_1_198

@[reducible] noncomputable def ec82752_2503_1_274 :
    Nat :=
  ec82752_2503_1_177 ec82752_2503_1_184

@[reducible] noncomputable def ec82752_2503_1_276 :
    Nat :=
  Nat.add ec82752_2503_1_152 ec82752_2503_1_181

@[reducible] noncomputable def ec82752_2503_1_278 :
    Nat :=
  ec82752_2503_1_213 ec82752_2503_1_168

@[reducible] noncomputable def ec82752_2503_1_279 :
    Nat :=
  Nat.add ec82752_2503_1_171 ec82752_2503_1_187

@[reducible] noncomputable def ec82752_2503_1_280 :
    Nat :=
  ec82752_2503_1_24 ec82752_2503_1_267

@[reducible] noncomputable def ec82752_2503_1_283 :
    Nat :=
  Nat.add ec82752_2503_1_220 ec82752_2503_1_146

@[reducible] noncomputable def ec82752_2503_1_285 :
    Nat :=
  Nat.add ec82752_2503_1_161 ec82752_2503_1_218

@[reducible] noncomputable def ec82752_2503_1_287 :
    Nat :=
  ec82752_2503_1_177 ec82752_2503_1_222

theorem ec82752_2503_1_290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec82752_2503_1_258) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec82752_2503_1_258 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

@[reducible] noncomputable def ec82752_2503_1_291 :
    Nat :=
  ec82752_2503_1_24 ec82752_2503_1_279

@[reducible] noncomputable def ec82752_2503_1_292 :
    Nat :=
  ec82752_2503_1_24 ec82752_2503_1_278

@[reducible] noncomputable def ec82752_2503_1_296 :
    Nat :=
  ec82752_2503_1_9 ec82752_2503_1_271

@[reducible] noncomputable def ec82752_2503_1_298 :
    Nat :=
  Nat.add ec82752_2503_1_208 ec82752_2503_1_222

@[reducible] noncomputable def ec82752_2503_1_304 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec82752_2503_1_283

@[reducible] noncomputable def ec82752_2503_1_305 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec82752_2503_1_285

theorem ec82752_2503_1_317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec82752_2503_1_310 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec82752_2503_1_310 P))) (ec82752_2503_1_310 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec82752_2503_1_310 P)

theorem ec82752_2503_1_321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec82752_2503_1_313 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec82752_2503_1_313 P))) (ec82752_2503_1_313 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec82752_2503_1_313 P)

theorem ec82752_2503_1_341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_2503_1_319 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_319 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_2503_1_319 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_319 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec82752_2503_1_319 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_319 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec82752_2503_1_319 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_319 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_2503_1_319 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_319 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_2503_1_319 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_319 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec82752_2503_1_319 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_319 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec82752_2503_1_319 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_319 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_2503_1_319 P) → @LE.le.{0} Real Real.instLE (ec82752_2503_1_319 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_319 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_319 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_319 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_319 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec82752_2503_1_319 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_319 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_319 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec82752_2503_1_319 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec82752_2503_1_319 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

theorem ec82752_2503_1_342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_2503_1_320 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_320 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_2503_1_320 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_320 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec82752_2503_1_320 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_320 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec82752_2503_1_320 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_320 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_2503_1_320 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_320 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_2503_1_320 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_320 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec82752_2503_1_320 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_320 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec82752_2503_1_320 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_320 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec82752_2503_1_320 P) → @LE.le.{0} Real Real.instLE (ec82752_2503_1_320 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_320 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_320 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_320 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_320 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec82752_2503_1_320 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_320 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec82752_2503_1_320 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec82752_2503_1_320 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec82752_2503_1_320 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

theorem ec82752_2503_1_352 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_2503_1_75 ec82752_2503_1_311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec82752_2503_1_75 ec82752_2503_1_311) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_75 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec82752_2503_1_75 ec82752_2503_1_311

theorem ec82752_2503_1_353 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_2503_1_75 ec82752_2503_1_311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_2503_1_75 ec82752_2503_1_311 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec82752_2503_1_75 ec82752_2503_1_311

theorem ec82752_2503_1_354 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_2503_1_75 ec82752_2503_1_311 ec82752_2503_1_75 ec82752_2503_1_311 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec82752_2503_1_75 ec82752_2503_1_311

theorem ec82752_2503_1_356 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_2503_1_75 ec82752_2503_1_311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec82752_2503_1_75 ec82752_2503_1_311) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_75 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec82752_2503_1_75 ec82752_2503_1_311

theorem ec82752_2503_1_359 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_355 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_355 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec82752_2503_1_355

theorem ec82752_2503_1_361 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_2503_1_355 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_2503_1_355 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec82752_2503_1_355

theorem ec82752_2503_1_365 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_355 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_355 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec82752_2503_1_355

theorem ec82752_2503_1_367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec82752_2503_1_358 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec82752_2503_1_358 P))) (ec82752_2503_1_358 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec82752_2503_1_358 P)

theorem ec82752_2503_1_369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec82752_2503_1_358 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec82752_2503_1_367 P).1

theorem ec82752_2503_1_373 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec82752_2503_1_47 ec82752_2503_1_345 ec82752_2503_1_47 ec82752_2503_1_345 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec82752_2503_1_47 ec82752_2503_1_345

theorem ec82752_2503_1_375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 (ec82752_2503_1_337 P) ec82752_2503_1_82 (ec82752_2503_1_337 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_130 (ec82752_2503_1_337 P)

theorem ec82752_2503_1_376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 (ec82752_2503_1_337 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_2503_1_82 (ec82752_2503_1_337 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_82 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_131 (ec82752_2503_1_337 P)

theorem ec82752_2503_1_378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 (ec82752_2503_1_337 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 (ec82752_2503_1_337 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_120 (ec82752_2503_1_337 P)

theorem ec82752_2503_1_380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 (ec82752_2503_1_337 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec82752_2503_1_82 (ec82752_2503_1_337 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_82 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_122 (ec82752_2503_1_337 P)

theorem ec82752_2503_1_382 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec82752_2503_1_47 ec82752_2503_1_345 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec82752_2503_1_47 ec82752_2503_1_345) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_2503_1_47 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec82752_2503_1_47 ec82752_2503_1_345

theorem ec82752_2503_1_383 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec82752_2503_1_47 ec82752_2503_1_345 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec82752_2503_1_47 ec82752_2503_1_345) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_2503_1_47 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec82752_2503_1_47 ec82752_2503_1_345

theorem ec82752_2503_1_385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_381 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_381 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec82752_2503_1_381 P)

theorem ec82752_2503_1_386 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_374 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_374 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec82752_2503_1_374

theorem ec82752_2503_1_387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_381 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_2503_1_381 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec82752_2503_1_381 P)

theorem ec82752_2503_1_388 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_374 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec82752_2503_1_374 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec82752_2503_1_374

theorem ec82752_2503_1_397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (ec82752_2503_1_306 P (ec82752_2503_1_55 P g)) (ec82752_2503_1_306 P g) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) ↦ @congrArg.{1, 1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (ec82752_2503_1_55 P g) g (ec82752_2503_1_306 P) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.rep_star P g)

theorem ec82752_2503_1_418 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec82752_2503_1_70 ec82752_2503_1_393 ec82752_2503_1_70 ec82752_2503_1_393 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec82752_2503_1_70 ec82752_2503_1_393

theorem ec82752_2503_1_488 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_2503_1_75 ec82752_2503_1_311 ec82752_2503_1_44 ec82752_2503_1_248 :=
  ec82752_2503_1_353 ec82752_2503_1_44 ec82752_2503_1_29 ec82752_2503_1_248 ec82752_2503_1_354

theorem ec82752_2503_1_493 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec82752_2503_1_47 ec82752_2503_1_345 ec82752_2503_1_26 ec82752_2503_1_164 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec82752_2503_1_47 ec82752_2503_1_345 ec82752_2503_1_26 ec82752_2503_1_252 ec82752_2503_1_164 ec82752_2503_1_373

theorem ec82752_2503_1_502 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec82752_2503_1_75 ec82752_2503_1_311 ec82752_2503_1_1 ec82752_2503_1_158 :=
  ec82752_2503_1_353 ec82752_2503_1_1 ec82752_2503_1_28 ec82752_2503_1_158 ec82752_2503_1_488

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From encoded lists to padded lists

At the initial scale match each block of the padding list to its right
translate by the corresponding small mask. Correct the translated list
modulo `ℓ^s` to obtain its encoding. At the final scale, centrality of the
translation allows us to use the same matching permutation at every label.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom_central)
open OAI.NumberTheory.ABC Decoder Transport Real

variable {P : ProbeParameters} {C : Setup P} {L : ℝ}
    (b : Pad C L)

attribute [local instance] s_ne_zero

variable (y : Label P → ℤ)

variable (hy : Admissible P y)
include hy

omit hy in
theorem ec27420_3653_1_396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_211 ec27420_3653_1_213) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_391 P (ec27420_3653_1_393 P)

omit hy in
theorem ec27420_3653_1_397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) ec27420_3653_1_229 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_224 ec27420_3653_1_229) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_238 P ec27420_3653_1_224 ec27420_3653_1_229 Bool.false Bool.true (ec27420_3653_1_396 P)

omit hy in
theorem ec27420_3653_1_400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (@LE.le.{0} Real Real.instLE (ec27420_3653_1_99 P) (ec27420_3653_1_96 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (@LE.le.{0} Real Real.instLE (ec27420_3653_1_99 P) (ec27420_3653_1_96 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P) (Nat.add ec27420_3653_1_245 ec27420_3653_1_247) (ec27420_3653_1_399 P (ec27420_3653_1_397 P (ec27420_3653_1_387 P (ec27420_3653_1_314 P (ec27420_3653_1_238 P ec27420_3653_1_185 ec27420_3653_1_203 Bool.true Bool.false (ec27420_3653_1_330 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec27420_3653_1_96 P) (ec27420_3653_1_99 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec27420_3653_1_99 P) (ec27420_3653_1_96 P) h) (ec27420_3653_1_188 P))) (ec27420_3653_1_357 P)))))) (@Eq.refl.{1} Bool Bool.true)

omit hy in
theorem ec27420_3653_1_401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec27420_3653_1_99 P) (ec27420_3653_1_96 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec27420_3653_1_99 P) (ec27420_3653_1_96 P)) (ec27420_3653_1_400 P)

omit hy in
theorem ec27420_3653_1_402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (J : Type) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), (∀ (j : J), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 385) (@instOfNatAtLeastTwo.{0} Real (nat_lit 385) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 384) (instOfNatNat (nat_lit 384))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 383) (instOfNatNat (nat_lit 383)))))))) (x j)) → ∀ (j : J), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec27420_3653_1_54) (x j) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (J : Type) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (hx : ∀ (j : J), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 385) (@instOfNatAtLeastTwo.{0} Real (nat_lit 385) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 384) (instOfNatNat (nat_lit 384))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 383) (instOfNatNat (nat_lit 383)))))))) (x j)) (j : J) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Tiny.mono (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (x j) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec27420_3653_1_54) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec27420_3653_1_55) (hx j) (ec27420_3653_1_401 P)

omit hy in
theorem ec27420_3653_1_403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (J : Type) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), (∀ (j : J), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 385) (@instOfNatAtLeastTwo.{0} Real (nat_lit 385) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 384) (instOfNatNat (nat_lit 384))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 383) (instOfNatNat (nat_lit 383)))))))) (x j)) → ∀ (j : J), @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.finite P C L b) C (fun (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.mask P C L b) (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.enc P C L b i (x j)) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.connFee P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (J : Type) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (hx : ∀ (j : J), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 385) (@instOfNatAtLeastTwo.{0} Real (nat_lit 385) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 384) (instOfNatNat (nat_lit 384))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 383) (instOfNatNat (nat_lit 383)))))))) (x j)) (j : J) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.start P C L b (x j) (ec27420_3653_1_402 P J x hx j)

omit hy in
theorem ec27420_3653_1_404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Admissible P y → ∀ (J : Type) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), (∀ (j : J), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 385) (@instOfNatAtLeastTwo.{0} Real (nat_lit 385) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 384) (instOfNatNat (nat_lit 384))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 383) (instOfNatNat (nat_lit 383)))))))) (x j)) → ∀ (j : J), @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.finite P C L b) C (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.enc P C L b i (@HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OAI.NumberTheory.ABC.Decoder.central.{0} Int Int.instCommRing (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.s_ne_zero P) (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P))) (x j))) (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OAI.NumberTheory.ABC.Decoder.central.{0} Int Int.instCommRing (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.s_ne_zero P) (y i)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.mask P C L b j)) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.connFee P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (hy : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Admissible P y) (J : Type) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (hx : ∀ (j : J), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 385) (@instOfNatAtLeastTwo.{0} Real (nat_lit 385) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 384) (instOfNatNat (nat_lit 384))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 383) (instOfNatNat (nat_lit 383)))))))) (x j)) (j : J) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.stop P C L b y (x j) (ec27420_3653_1_402 P J x hx j) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.fits_central P y hy (x j) (hx j))

omit hy in
theorem ec27420_3653_1_405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (J : Type) (ec_h0 : Fintype.{0} J) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), (∀ (j : J), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 385) (@instOfNatAtLeastTwo.{0} Real (nat_lit 385) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 384) (instOfNatNat (nat_lit 384))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 383) (instOfNatNat (nat_lit 383)))))))) (x j)) → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) (@instFintypeProd.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) ec_h0 (ec27420_3653_1_19 P C L b)) C (ec27420_3653_1_64 P C L b J) (ec27420_3653_1_80 P C L b J x) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.connFee P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (J : Type) (ec_h0 : Fintype.{0} J) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (hx : ∀ (j : J), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 385) (@instOfNatAtLeastTwo.{0} Real (nat_lit 385) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 384) (instOfNatNat (nat_lit 384))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 383) (instOfNatNat (nat_lit 383)))))))) (x j)) ↦ @ec27420_3653_1_48 P C L b J ec_h0 (ec27420_3653_1_64 P C L b J) (ec27420_3653_1_80 P C L b J x) (ec27420_3653_1_403 P C L b J x hx)

omit hy in
theorem ec27420_3653_1_406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Admissible P y → ∀ (J : Type) (ec_h0 : Fintype.{0} J) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), (∀ (j : J), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 385) (@instOfNatAtLeastTwo.{0} Real (nat_lit 385) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 384) (instOfNatNat (nat_lit 384))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 383) (instOfNatNat (nat_lit 383)))))))) (x j)) → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) (@instFintypeProd.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) ec_h0 (ec27420_3653_1_19 P C L b)) C (ec27420_3653_1_163 P C L b y J x) (ec27420_3653_1_150 P C L b y J) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.connFee P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (hy : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Admissible P y) (J : Type) (ec_h0 : Fintype.{0} J) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (hx : ∀ (j : J), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 385) (@instOfNatAtLeastTwo.{0} Real (nat_lit 385) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 384) (instOfNatNat (nat_lit 384))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 383) (instOfNatNat (nat_lit 383)))))))) (x j)) ↦ @ec27420_3653_1_48 P C L b J ec_h0 (ec27420_3653_1_163 P C L b y J x) (ec27420_3653_1_150 P C L b y J) (ec27420_3653_1_404 P C L b y hy J x hx)

omit hy in
theorem ec27420_3653_1_407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (J : Type) (ec_h0 : Fintype.{0} J) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), (∀ (j : J), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 385) (@instOfNatAtLeastTwo.{0} Real (nat_lit 385) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 384) (instOfNatNat (nat_lit 384))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 383) (instOfNatNat (nat_lit 383)))))))) (x j)) → ∀ (l : Real), @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) (ec27420_3653_1_44 P C L b J ec_h0) C (ec27420_3653_1_80 P C L b J x) (ec27420_3653_1_163 P C L b y J x) l → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) (ec27420_3653_1_44 P C L b J ec_h0) C (ec27420_3653_1_64 P C L b J) (ec27420_3653_1_163 P C L b y J x) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.connFee P) l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (J : Type) (ec_h0 : Fintype.{0} J) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (hx : ∀ (j : J), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 385) (@instOfNatAtLeastTwo.{0} Real (nat_lit 385) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 384) (instOfNatNat (nat_lit 384))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 383) (instOfNatNat (nat_lit 383)))))))) (x j)) (l : Real) ↦ @ec27420_3653_1_107 P C L b J ec_h0 (ec27420_3653_1_80 P C L b J x) (ec27420_3653_1_163 P C L b y J x) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.connFee P) l (ec27420_3653_1_405 P C L b J ec_h0 x hx)

omit hy in
theorem ec27420_3653_1_416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (J : Type) (ec_h0 : Fintype.{0} J) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), (∀ (j : J), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 385) (@instOfNatAtLeastTwo.{0} Real (nat_lit 385) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 384) (instOfNatNat (nat_lit 384))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 383) (instOfNatNat (nat_lit 383)))))))) (x j)) → ∀ (l : Real), @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.FoldableTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) J ec_h0 (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.finite P C L b) C (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.enc P C L b) x (fun (j : J) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OAI.NumberTheory.ABC.Decoder.central.{0} Int Int.instCommRing (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.s_ne_zero P) (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P))) (x j)) l → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) (ec27420_3653_1_44 P C L b J ec_h0) C (ec27420_3653_1_64 P C L b J) (ec27420_3653_1_163 P C L b y J x) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.connFee P) l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (J : Type) (ec_h0 : Fintype.{0} J) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (hx : ∀ (j : J), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 385) (@instOfNatAtLeastTwo.{0} Real (nat_lit 385) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 384) (instOfNatNat (nat_lit 384))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 383) (instOfNatNat (nat_lit 383)))))))) (x j)) (l : Real) (t : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.FoldableTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) J ec_h0 (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.finite P C L b) C (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.enc P C L b) x (fun (j : J) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OAI.NumberTheory.ABC.Decoder.central.{0} Int Int.instCommRing (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.s_ne_zero P) (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P))) (x j)) l) ↦ ec27420_3653_1_407 P C L b y J ec_h0 x hx l (@Eq.mp.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) (ec27420_3653_1_44 P C L b J ec_h0) C (ec27420_3653_1_164 P C L b J x) (ec27420_3653_1_186 P C L b y J x) l) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) (ec27420_3653_1_44 P C L b J ec_h0) C (ec27420_3653_1_80 P C L b J x) (ec27420_3653_1_163 P C L b y J x) l) (@congrFun'.{1, 1} Real Prop (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) (ec27420_3653_1_44 P C L b J ec_h0) C (ec27420_3653_1_164 P C L b J x) (ec27420_3653_1_186 P C L b y J x)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) (ec27420_3653_1_44 P C L b J ec_h0) C (ec27420_3653_1_80 P C L b J x) (ec27420_3653_1_163 P C L b y J x)) (@congr.{1, 1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (Real → Prop) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) (ec27420_3653_1_44 P C L b J ec_h0) C (ec27420_3653_1_164 P C L b J x)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) (ec27420_3653_1_44 P C L b J ec_h0) C (ec27420_3653_1_80 P C L b J x)) (ec27420_3653_1_186 P C L b y J x) (ec27420_3653_1_163 P C L b y J x) (@congrArg.{1, 1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) ((OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → Real → Prop) (ec27420_3653_1_164 P C L b J x) (ec27420_3653_1_80 P C L b J x) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) (ec27420_3653_1_44 P C L b J ec_h0) C) (@ec27420_3653_1_46 P C L b J (ec27420_3653_1_164 P C L b J x) (ec27420_3653_1_80 P C L b J x) fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @ec27420_3653_1_51 P C L b J (fun (x_1 : Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) ↦ ec27420_3653_1_408 P C L b i (ec27420_3653_1_126 P (x (@Prod.fst.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) x_1))) (@Prod.snd.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) x_1)) (fun (x_1 : Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) ↦ ec27420_3653_1_408 P C L b i (x (@Prod.fst.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) x_1)) (@Prod.snd.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) x_1)) fun (jb : Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) ↦ @ec27420_3653_1_33 P C L b (ec27420_3653_1_409 P C L b i (ec27420_3653_1_411 P C L b J x jb)) (ec27420_3653_1_409 P C L b i (ec27420_3653_1_410 P C L b J x jb)) (@ec27420_3653_1_38 P C L b (ec27420_3653_1_411 P C L b J x jb) (ec27420_3653_1_410 P C L b J x jb) (ec27420_3653_1_409 P C L b i) (ec27420_3653_1_65 P (ec27420_3653_1_410 P C L b J x jb))) (@Prod.snd.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) jb))) (@ec27420_3653_1_46 P C L b J (ec27420_3653_1_186 P C L b y J x) (ec27420_3653_1_163 P C L b y J x) fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @ec27420_3653_1_51 P C L b J (fun (x_1 : Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) ↦ ec27420_3653_1_412 P C L b i (ec27420_3653_1_126 P (ec27420_3653_1_110 P y (x (@Prod.fst.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) x_1)))) (@Prod.snd.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) x_1)) (fun (x_1 : Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) ↦ ec27420_3653_1_412 P C L b i (ec27420_3653_1_110 P y (x (@Prod.fst.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) x_1))) (@Prod.snd.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) x_1)) fun (jb : Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) ↦ @ec27420_3653_1_33 P C L b (ec27420_3653_1_413 P C L b i (ec27420_3653_1_415 P C L b y J x jb)) (ec27420_3653_1_413 P C L b i (ec27420_3653_1_414 P C L b y J x jb)) (@ec27420_3653_1_38 P C L b (ec27420_3653_1_415 P C L b y J x jb) (ec27420_3653_1_414 P C L b y J x jb) (ec27420_3653_1_413 P C L b i) (ec27420_3653_1_65 P (ec27420_3653_1_414 P C L b y J x jb))) (@Prod.snd.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) jb))) l) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.FoldableTransport.forward P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) J ec_h0 (ec27420_3653_1_19 P C L b) C (ec27420_3653_1_16 P C L b) x (fun (j : J) ↦ ec27420_3653_1_110 P y (x j)) l t (ec27420_3653_1_68 P)))

omit hy in
theorem ec27420_3653_1_417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (J : Type) (ec_h0 : Fintype.{0} J) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), (∀ (j : J), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 385) (@instOfNatAtLeastTwo.{0} Real (nat_lit 385) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 384) (instOfNatNat (nat_lit 384))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 383) (instOfNatNat (nat_lit 383)))))))) (x j)) → ∀ (l : Real), @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.FoldableTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) J ec_h0 (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.finite P C L b) C (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.enc P C L b) x (fun (j : J) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OAI.NumberTheory.ABC.Decoder.central.{0} Int Int.instCommRing (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.s_ne_zero P) (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P))) (x j)) l → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) (ec27420_3653_1_44 P C L b J ec_h0) C (ec27420_3653_1_163 P C L b y J x) (ec27420_3653_1_150 P C L b y J) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.connFee P) → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) (ec27420_3653_1_44 P C L b J ec_h0) C (ec27420_3653_1_64 P C L b J) (ec27420_3653_1_150 P C L b y J) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.connFee P) l) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.connFee P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (J : Type) (ec_h0 : Fintype.{0} J) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (hx : ∀ (j : J), @OAI.NumberTheory.ABC.Effective.Fold.Tiny (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 385) (@instOfNatAtLeastTwo.{0} Real (nat_lit 385) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 384) (instOfNatNat (nat_lit 384))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 383) (instOfNatNat (nat_lit 383)))))))) (x j)) (l : Real) (t : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.FoldableTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) J ec_h0 (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.finite P C L b) C (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.enc P C L b) x (fun (j : J) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OAI.NumberTheory.ABC.Decoder.central.{0} Int Int.instCommRing (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.s_ne_zero P) (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P))) (x j)) l) ↦ @ec27420_3653_1_107 P C L b J ec_h0 (ec27420_3653_1_163 P C L b y J x) (ec27420_3653_1_150 P C L b y J) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.connFee P) l) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.connFee P) (ec27420_3653_1_416 P C L b y J ec_h0 x hx l t)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Wrap a ride realizing a central translation to transport pads. -/
theorem Pad.wrap {J : Type} [Fintype J] {x : J → Mask P} (hx : ∀ j, _root_.OAI.NumberTheory.ABC.Effective.Fold.Tiny (span P 385) (x j))
    {l : ℝ}
    (t : FoldableTransport C b.enc x (fun j => central P.s (y P.star) * x j) l) :
    CongruentTransport C (fun _ (j : J × b.I) => b.mask j.2)
      (fun i j => central P.s (y i) * b.mask j.2)
      (connFee P + l + connFee P) := by
  exact (by rename_i ec_h0; exact (ec27420_3653_1_417 P C L b y J ec_h0 x hx l t (ec27420_3653_1_406 P C L b y hy J ec_h0 x hx)))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


