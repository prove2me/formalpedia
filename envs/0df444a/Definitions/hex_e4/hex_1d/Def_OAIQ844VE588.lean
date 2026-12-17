-- Prove2me | Definitions.hex_e4.hex_1d.Def_OAIQ844VE588
-- name    : OAIQ844VE588
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T07:59:14.14935+00:00
-- url     : https://prove2.me/theorems/e41dd614-02f4-5468-b85e-4ee116418ef7
-- title:
--   Definitions bundle OAIQ844VE588 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 704 declarations of OpenAI's Lean: 393 definitions and 311 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1008`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1031`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1032`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1044`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1048`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1050`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1051`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1054`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1055`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1056`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1067`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1074`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1078`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1082`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1085`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1086`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1089`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1090`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1096`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1098`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1099`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1158`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1159`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1162`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1166`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1167` and 353 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_NetworkExistence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/NetworkExistence.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE576` and `OAIQ844VE581` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE592` and `OAIQ844VE593`.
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
import Definitions.hex_f0.hex_9b.Def_OAIQ844VE576
import Definitions.hex_83.hex_93.Def_OAIQ844VE581

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_NetworkExistence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

variable {P} (r : Plan P)

namespace Plan

@[reducible] noncomputable def ec53021_3195_1_172 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_141

@[reducible] noncomputable def ec53021_3195_1_203 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_144

@[reducible] noncomputable def ec53021_3195_1_209 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_155

@[reducible] noncomputable def ec53021_3195_1_211 :
    Nat :=
  ec53021_3195_1_209 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_284 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_214

@[reducible] noncomputable def ec53021_3195_1_286 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_214

@[reducible] noncomputable def ec53021_3195_1_293 :
    Nat :=
  ec53021_3195_1_286 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_353 :
    Nat :=
  ec53021_3195_1_284 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_372 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_288

@[reducible] noncomputable def ec53021_3195_1_378 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_288

@[reducible] noncomputable def ec53021_3195_1_394 :
    Nat :=
  ec53021_3195_1_286 ec53021_3195_1_46

@[reducible] noncomputable def ec53021_3195_1_404 :
    Nat :=
  ec53021_3195_1_378 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_436 :
    Nat :=
  ec53021_3195_1_284 ec53021_3195_1_46

@[reducible] noncomputable def ec53021_3195_1_455 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3195_1_436

@[reducible] noncomputable def ec53021_3195_1_457 :
    Nat :=
  ec53021_3195_1_286 ec53021_3195_1_68

@[reducible] noncomputable def ec53021_3195_1_462 :
    Nat :=
  ec53021_3195_1_372 ec53021_3195_1_44

@[reducible] noncomputable def ec53021_3195_1_479 :
    Nat :=
  ec53021_3195_1_378 ec53021_3195_1_44

@[reducible] noncomputable def ec53021_3195_1_488 :
    Nat :=
  ec53021_3195_1_378 ec53021_3195_1_66

@[reducible] noncomputable def ec53021_3195_1_490 :
    Nat :=
  ec53021_3195_1_284 ec53021_3195_1_167

@[reducible] noncomputable def ec53021_3195_1_495 :
    Nat :=
  Nat.mul (nat_lit 2) ec53021_3195_1_462

@[reducible] noncomputable def ec53021_3195_1_503 :
    Nat :=
  ec53021_3195_1_372 ec53021_3195_1_66

@[reducible] noncomputable def ec53021_3195_1_510 :
    Nat :=
  ec53021_3195_1_286 ec53021_3195_1_167

@[reducible] noncomputable def ec53021_3195_1_530 :
    Nat :=
  ec53021_3195_1_378 ec53021_3195_1_142

@[reducible] noncomputable def ec53021_3195_1_533 :
    Nat :=
  ec53021_3195_1_372 ec53021_3195_1_142

@[reducible] noncomputable def ec53021_3195_1_545 :
    Nat :=
  ec53021_3195_1_378 ec53021_3195_1_213

@[reducible] noncomputable def ec53021_3195_1_557 :
    Nat :=
  ec53021_3195_1_372 ec53021_3195_1_213

@[reducible] noncomputable def ec53021_3195_1_567 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_554

@[reducible] noncomputable def ec53021_3195_1_569 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_554

@[reducible] noncomputable def ec53021_3195_1_572 :
    Nat :=
  ec53021_3195_1_567 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_573 :
    Nat :=
  ec53021_3195_1_569 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_597 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_590

@[reducible] noncomputable def ec53021_3195_1_601 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_590

@[reducible] noncomputable def ec53021_3195_1_612 :
    Nat :=
  ec53021_3195_1_601 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_613 :
    Nat :=
  ec53021_3195_1_597 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_620 :
    Nat :=
  ec53021_3195_1_567 ec53021_3195_1_11

@[reducible] noncomputable def ec53021_3195_1_622 :
    Nat :=
  Nat.add ec53021_3195_1_293 ec53021_3195_1_394

@[reducible] noncomputable def ec53021_3195_1_629 :
    Nat :=
  ec53021_3195_1_569 ec53021_3195_1_11

@[reducible] noncomputable def ec53021_3195_1_640 :
    Nat :=
  Nat.mul (nat_lit 70) ec53021_3195_1_612

@[reducible] noncomputable def ec53021_3195_1_641 :
    Nat :=
  ec53021_3195_1_567 ec53021_3195_1_92

@[reducible] noncomputable def ec53021_3195_1_642 :
    Nat :=
  ec53021_3195_1_597 ec53021_3195_1_38

@[reducible] noncomputable def ec53021_3195_1_643 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3195_1_620

@[reducible] noncomputable def ec53021_3195_1_646 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3195_1_612

@[reducible] noncomputable def ec53021_3195_1_651 :
    Nat :=
  Nat.mul (nat_lit 70) ec53021_3195_1_620

@[reducible] noncomputable def ec53021_3195_1_653 :
    Nat :=
  ec53021_3195_1_601 ec53021_3195_1_38

@[reducible] noncomputable def ec53021_3195_1_654 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53021_3195_1_613

@[reducible] noncomputable def ec53021_3195_1_658 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53021_3195_1_629

@[reducible] noncomputable def ec53021_3195_1_669 :
    Nat :=
  ec53021_3195_1_569 ec53021_3195_1_92

@[reducible] noncomputable def ec53021_3195_1_684 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3195_1_653

@[reducible] noncomputable def ec53021_3195_1_687 :
    Nat :=
  Nat.add ec53021_3195_1_404 ec53021_3195_1_479

@[reducible] noncomputable def ec53021_3195_1_691 :
    Nat :=
  ec53021_3195_1_567 ec53021_3195_1_150

@[reducible] noncomputable def ec53021_3195_1_692 :
    Nat :=
  ec53021_3195_1_597 ec53021_3195_1_90

@[reducible] noncomputable def ec53021_3195_1_699 :
    Nat :=
  ec53021_3195_1_569 ec53021_3195_1_150

@[reducible] noncomputable def ec53021_3195_1_701 :
    Nat :=
  ec53021_3195_1_601 ec53021_3195_1_90

@[reducible] noncomputable def ec53021_3195_1_703 :
    Nat :=
  Nat.add ec53021_3195_1_490 ec53021_3195_1_353

@[reducible] noncomputable def ec53021_3195_1_710 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 60446290980731458735308729)) ec53021_3195_1_646

@[reducible] noncomputable def ec53021_3195_1_712 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 922337203685477580729)) ec53021_3195_1_643

@[reducible] noncomputable def ec53021_3195_1_716 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3195_1_692

@[reducible] noncomputable def ec53021_3195_1_718 :
    Nat :=
  ec53021_3195_1_597 ec53021_3195_1_156

@[reducible] noncomputable def ec53021_3195_1_719 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3195_1_699

@[reducible] noncomputable def ec53021_3195_1_733 :
    Nat :=
  ec53021_3195_1_567 ec53021_3195_1_268

@[reducible] noncomputable def ec53021_3195_1_737 :
    Nat :=
  ec53021_3195_1_569 ec53021_3195_1_268

@[reducible] noncomputable def ec53021_3195_1_740 :
    Nat :=
  Nat.mul (nat_lit 1) ec53021_3195_1_691

@[reducible] noncomputable def ec53021_3195_1_743 :
    Nat :=
  ec53021_3195_1_601 ec53021_3195_1_156

@[reducible] noncomputable def ec53021_3195_1_750 :
    Nat :=
  ec53021_3195_1_597 ec53021_3195_1_237

@[reducible] noncomputable def ec53021_3195_1_763 :
    Nat :=
  ec53021_3195_1_601 ec53021_3195_1_237

@[reducible] noncomputable def ec53021_3195_1_769 :
    Nat :=
  ec53021_3195_1_569 ec53021_3195_1_301

@[reducible] noncomputable def ec53021_3195_1_773 :
    Nat :=
  ec53021_3195_1_567 ec53021_3195_1_301

@[reducible] noncomputable def ec53021_3195_1_784 :
    Nat :=
  ec53021_3195_1_569 ec53021_3195_1_438

@[reducible] noncomputable def ec53021_3195_1_786 :
    Nat :=
  ec53021_3195_1_597 ec53021_3195_1_346

@[reducible] noncomputable def ec53021_3195_1_787 :
    Nat :=
  ec53021_3195_1_567 ec53021_3195_1_438

@[reducible] noncomputable def ec53021_3195_1_798 :
    Nat :=
  Nat.mul (nat_lit 2) ec53021_3195_1_763

@[reducible] noncomputable def ec53021_3195_1_801 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3195_1_750

@[reducible] noncomputable def ec53021_3195_1_803 :
    Nat :=
  Nat.add ec53021_3195_1_495 ec53021_3195_1_488

@[reducible] noncomputable def ec53021_3195_1_804 :
    Nat :=
  Nat.add ec53021_3195_1_545 ec53021_3195_1_404

@[reducible] noncomputable def ec53021_3195_1_805 :
    Nat :=
  ec53021_3195_1_601 ec53021_3195_1_346

@[reducible] noncomputable def ec53021_3195_1_815 :
    Nat :=
  ec53021_3195_1_569 ec53021_3195_1_474

@[reducible] noncomputable def ec53021_3195_1_818 :
    Nat :=
  ec53021_3195_1_597 ec53021_3195_1_399

@[reducible] noncomputable def ec53021_3195_1_819 :
    Nat :=
  Nat.add ec53021_3195_1_503 ec53021_3195_1_530

@[reducible] noncomputable def ec53021_3195_1_830 :
    Nat :=
  ec53021_3195_1_601 ec53021_3195_1_399

@[reducible] noncomputable def ec53021_3195_1_837 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_824

@[reducible] noncomputable def ec53021_3195_1_838 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_824

@[reducible] noncomputable def ec53021_3195_1_842 :
    Nat :=
  ec53021_3195_1_837 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_849 :
    Nat :=
  ec53021_3195_1_597 ec53021_3195_1_465

@[reducible] noncomputable def ec53021_3195_1_854 :
    Nat :=
  ec53021_3195_1_838 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_857 :
    Nat :=
  Nat.mul (nat_lit 2) ec53021_3195_1_818

@[reducible] noncomputable def ec53021_3195_1_858 :
    Nat :=
  ec53021_3195_1_569 ec53021_3195_1_505

@[reducible] noncomputable def ec53021_3195_1_859 :
    Nat :=
  ec53021_3195_1_601 ec53021_3195_1_465

@[reducible] noncomputable def ec53021_3195_1_860 :
    Nat :=
  ec53021_3195_1_567 ec53021_3195_1_505

@[reducible] noncomputable def ec53021_3195_1_867 :
    Nat :=
  ec53021_3195_1_31 ec53021_3195_1_819

@[reducible] noncomputable def ec53021_3195_1_872 :
    Nat :=
  Nat.mul (nat_lit 69) ec53021_3195_1_854

@[reducible] noncomputable def ec53021_3195_1_876 :
    Nat :=
  ec53021_3195_1_601 ec53021_3195_1_491

@[reducible] noncomputable def ec53021_3195_1_880 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3195_1_842

@[reducible] noncomputable def ec53021_3195_1_884 :
    Nat :=
  ec53021_3195_1_567 ec53021_3195_1_524

@[reducible] noncomputable def ec53021_3195_1_886 :
    Nat :=
  ec53021_3195_1_569 ec53021_3195_1_524

@[reducible] noncomputable def ec53021_3195_1_888 :
    Nat :=
  ec53021_3195_1_838 ec53021_3195_1_8

@[reducible] noncomputable def ec53021_3195_1_889 :
    Nat :=
  ec53021_3195_1_597 ec53021_3195_1_491

@[reducible] noncomputable def ec53021_3195_1_892 :
    Nat :=
  ec53021_3195_1_837 ec53021_3195_1_8

@[reducible] noncomputable def ec53021_3195_1_897 :
    Nat :=
  ec53021_3195_1_601 ec53021_3195_1_517

@[reducible] noncomputable def ec53021_3195_1_898 :
    Nat :=
  ec53021_3195_1_838 ec53021_3195_1_80

@[reducible] noncomputable def ec53021_3195_1_899 :
    Nat :=
  ec53021_3195_1_597 ec53021_3195_1_517

@[reducible] noncomputable def ec53021_3195_1_902 :
    Nat :=
  ec53021_3195_1_837 ec53021_3195_1_80

@[reducible] noncomputable def ec53021_3195_1_906 :
    Nat :=
  Nat.add ec53021_3195_1_622 ec53021_3195_1_490

@[reducible] noncomputable def ec53021_3195_1_908 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 72518)) ec53021_3195_1_880

@[reducible] noncomputable def ec53021_3195_1_923 :
    Nat :=
  ec53021_3195_1_601 ec53021_3195_1_546

@[reducible] noncomputable def ec53021_3195_1_925 :
    Nat :=
  ec53021_3195_1_837 ec53021_3195_1_154

@[reducible] noncomputable def ec53021_3195_1_930 :
    Nat :=
  ec53021_3195_1_597 ec53021_3195_1_546

@[reducible] noncomputable def ec53021_3195_1_931 :
    Nat :=
  Nat.mul (nat_lit 1) ec53021_3195_1_902

@[reducible] noncomputable def ec53021_3195_1_932 :
    Nat :=
  Nat.mul (nat_lit 594) ec53021_3195_1_898

@[reducible] noncomputable def ec53021_3195_1_933 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3195_1_902

@[reducible] noncomputable def ec53021_3195_1_937 :
    Nat :=
  ec53021_3195_1_838 ec53021_3195_1_154

@[reducible] noncomputable def ec53021_3195_1_938 :
    Nat :=
  Nat.add ec53021_3195_1_457 ec53021_3195_1_703

@[reducible] noncomputable def ec53021_3195_1_951 :
    Nat :=
  ec53021_3195_1_838 ec53021_3195_1_246

@[reducible] noncomputable def ec53021_3195_1_957 :
    Nat :=
  ec53021_3195_1_837 ec53021_3195_1_246

@[reducible] noncomputable def ec53021_3195_1_985 :
    Nat :=
  ec53021_3195_1_837 ec53021_3195_1_298

@[reducible] noncomputable def ec53021_3195_1_989 :
    Nat :=
  ec53021_3195_1_838 ec53021_3195_1_298

@[reducible] noncomputable def ec53021_3195_1_997 :
    Nat :=
  ec53021_3195_1_837 ec53021_3195_1_385

@[reducible] noncomputable def ec53021_3195_1_999 :
    Nat :=
  ec53021_3195_1_838 ec53021_3195_1_385

@[reducible] noncomputable def ec53021_3195_1_1008 :
    Nat :=
  Nat.add ec53021_3195_1_557 ec53021_3195_1_687

@[reducible] noncomputable def ec53021_3195_1_1031 :
    Nat :=
  ec53021_3195_1_837 ec53021_3195_1_482

@[reducible] noncomputable def ec53021_3195_1_1032 :
    Nat :=
  ec53021_3195_1_838 ec53021_3195_1_482

@[reducible] noncomputable def ec53021_3195_1_1044 :
    Nat :=
  ec53021_3195_1_31 ec53021_3195_1_1008

@[reducible] noncomputable def ec53021_3195_1_1048 :
    Nat :=
  Nat.add ec53021_3195_1_533 ec53021_3195_1_804

@[reducible] noncomputable def ec53021_3195_1_1050 :
    Nat :=
  ec53021_3195_1_837 ec53021_3195_1_498

@[reducible] noncomputable def ec53021_3195_1_1051 :
    Nat :=
  ec53021_3195_1_838 ec53021_3195_1_498

@[reducible] noncomputable def ec53021_3195_1_1054 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_3195_1_1032

@[reducible] noncomputable def ec53021_3195_1_1055 :
    Nat :=
  Nat.add ec53021_3195_1_654 ec53021_3195_1_642

@[reducible] noncomputable def ec53021_3195_1_1056 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_3195_1_1031

@[reducible] noncomputable def ec53021_3195_1_1067 :
    Nat :=
  ec53021_3195_1_837 ec53021_3195_1_526

@[reducible] noncomputable def ec53021_3195_1_1074 :
    Nat :=
  ec53021_3195_1_838 ec53021_3195_1_526

@[reducible] noncomputable def ec53021_3195_1_1078 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3276799)) ec53021_3195_1_1055

@[reducible] noncomputable def ec53021_3195_1_1082 :
    Nat :=
  ec53021_3195_1_31 ec53021_3195_1_1048

@[reducible] noncomputable def ec53021_3195_1_1085 :
    Nat :=
  Nat.mul (nat_lit 11) ec53021_3195_1_1067

@[reducible] noncomputable def ec53021_3195_1_1086 :
    Nat :=
  Nat.add ec53021_3195_1_641 ec53021_3195_1_740

@[reducible] noncomputable def ec53021_3195_1_1089 :
    Nat :=
  Nat.mul (nat_lit 200) ec53021_3195_1_1067

@[reducible] noncomputable def ec53021_3195_1_1090 :
    Nat :=
  Nat.add ec53021_3195_1_684 ec53021_3195_1_701

@[reducible] noncomputable def ec53021_3195_1_1096 :
    Nat :=
  ec53021_3195_1_838 ec53021_3195_1_558

@[reducible] noncomputable def ec53021_3195_1_1098 :
    Nat :=
  Nat.add ec53021_3195_1_719 ec53021_3195_1_651

@[reducible] noncomputable def ec53021_3195_1_1099 :
    Nat :=
  Nat.mul (nat_lit 214) ec53021_3195_1_1074

@[reducible] noncomputable def ec53021_3195_1_1101 :
    Nat :=
  Nat.add ec53021_3195_1_906 ec53021_3195_1_455

@[reducible] noncomputable def ec53021_3195_1_1103 :
    Nat :=
  ec53021_3195_1_837 ec53021_3195_1_558

@[reducible] noncomputable def ec53021_3195_1_1118 :
    Nat :=
  ec53021_3195_1_837 ec53021_3195_1_589

@[reducible] noncomputable def ec53021_3195_1_1119 :
    Nat :=
  ec53021_3195_1_838 ec53021_3195_1_589

@[reducible] noncomputable def ec53021_3195_1_1120 :
    Nat :=
  ec53021_3195_1_30 ec53021_3195_1_1090

@[reducible] noncomputable def ec53021_3195_1_1123 :
    Nat :=
  Nat.add ec53021_3195_1_858 ec53021_3195_1_572

@[reducible] noncomputable def ec53021_3195_1_1124 :
    Nat :=
  ec53021_3195_1_838 ec53021_3195_1_625

@[reducible] noncomputable def ec53021_3195_1_1126 :
    Nat :=
  Nat.add ec53021_3195_1_801 ec53021_3195_1_640

@[reducible] noncomputable def ec53021_3195_1_1127 :
    Nat :=
  Nat.add ec53021_3195_1_733 ec53021_3195_1_740

@[reducible] noncomputable def ec53021_3195_1_1131 :
    Nat :=
  ec53021_3195_1_837 ec53021_3195_1_625

@[reducible] noncomputable def ec53021_3195_1_1136 :
    Nat :=
  Nat.add ec53021_3195_1_737 ec53021_3195_1_773

@[reducible] noncomputable def ec53021_3195_1_1138 :
    Nat :=
  ec53021_3195_1_838 ec53021_3195_1_660

@[reducible] noncomputable def ec53021_3195_1_1140 :
    Nat :=
  ec53021_3195_1_837 ec53021_3195_1_660

@[reducible] noncomputable def ec53021_3195_1_1150 :
    Nat :=
  ec53021_3195_1_49 ec53021_3195_1_1123

@[reducible] noncomputable def ec53021_3195_1_1158 :
    Nat :=
  ec53021_3195_1_837 ec53021_3195_1_695

@[reducible] noncomputable def ec53021_3195_1_1159 :
    Nat :=
  ec53021_3195_1_838 ec53021_3195_1_695

@[reducible] noncomputable def ec53021_3195_1_1162 :
    Nat :=
  ec53021_3195_1_49 ec53021_3195_1_1136

@[reducible] noncomputable def ec53021_3195_1_1166 :
    Nat :=
  Nat.add ec53021_3195_1_658 ec53021_3195_1_886

@[reducible] noncomputable def ec53021_3195_1_1167 :
    Nat :=
  ec53021_3195_1_837 ec53021_3195_1_725

@[reducible] noncomputable def ec53021_3195_1_1169 :
    Nat :=
  ec53021_3195_1_838 ec53021_3195_1_725

@[reducible] noncomputable def ec53021_3195_1_1173 :
    Nat :=
  ec53021_3195_1_838 ec53021_3195_1_774

@[reducible] noncomputable def ec53021_3195_1_1174 :
    Nat :=
  Nat.add ec53021_3195_1_857 ec53021_3195_1_743

@[reducible] noncomputable def ec53021_3195_1_1175 :
    Nat :=
  ec53021_3195_1_837 ec53021_3195_1_774

@[reducible] noncomputable def ec53021_3195_1_1176 :
    Nat :=
  Nat.add ec53021_3195_1_769 ec53021_3195_1_815

@[reducible] noncomputable def ec53021_3195_1_1178 :
    Nat :=
  Nat.add ec53021_3195_1_805 ec53021_3195_1_798

@[reducible] noncomputable def ec53021_3195_1_1180 :
    Nat :=
  ec53021_3195_1_49 ec53021_3195_1_1166

@[reducible] noncomputable def ec53021_3195_1_1186 :
    Nat :=
  Nat.add ec53021_3195_1_889 ec53021_3195_1_718

@[reducible] noncomputable def ec53021_3195_1_1187 :
    Nat :=
  ec53021_3195_1_838 ec53021_3195_1_802

@[reducible] noncomputable def ec53021_3195_1_1188 :
    Nat :=
  ec53021_3195_1_837 ec53021_3195_1_802

@[reducible] noncomputable def ec53021_3195_1_1190 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3195_1_1175

@[reducible] noncomputable def ec53021_3195_1_1196 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_3195_1_1173

@[reducible] noncomputable def ec53021_3195_1_1207 :
    Nat :=
  ec53021_3195_1_49 ec53021_3195_1_1176

@[reducible] noncomputable def ec53021_3195_1_1208 :
    Nat :=
  ec53021_3195_1_49 ec53021_3195_1_1174

@[reducible] noncomputable def ec53021_3195_1_1220 :
    Nat :=
  Nat.add ec53021_3195_1_786 ec53021_3195_1_859

@[reducible] noncomputable def ec53021_3195_1_1226 :
    Nat :=
  ec53021_3195_1_49 ec53021_3195_1_1186

@[reducible] noncomputable def ec53021_3195_1_1227 :
    Nat :=
  Nat.add ec53021_3195_1_716 ec53021_3195_1_930

@[reducible] noncomputable def ec53021_3195_1_1228 :
    Nat :=
  Nat.add ec53021_3195_1_787 ec53021_3195_1_884

@[reducible] noncomputable def ec53021_3195_1_1234 :
    Nat :=
  ec53021_3195_1_49 ec53021_3195_1_1220

@[reducible] noncomputable def ec53021_3195_1_1247 :
    Nat :=
  ec53021_3195_1_49 ec53021_3195_1_1227

@[reducible] noncomputable def ec53021_3195_1_1248 :
    Nat :=
  ec53021_3195_1_6 ec53021_3195_1_1228

@[reducible] noncomputable def ec53021_3195_1_1254 :
    Nat :=
  Nat.add ec53021_3195_1_849 ec53021_3195_1_876

@[reducible] noncomputable def ec53021_3195_1_1255 :
    Nat :=
  Nat.add ec53021_3195_1_886 ec53021_3195_1_860

@[reducible] noncomputable def ec53021_3195_1_1265 :
    Nat :=
  Nat.add ec53021_3195_1_830 ec53021_3195_1_923

@[reducible] noncomputable def ec53021_3195_1_1266 :
    Nat :=
  Nat.add ec53021_3195_1_573 ec53021_3195_1_1086

@[reducible] noncomputable def ec53021_3195_1_1267 :
    Nat :=
  ec53021_3195_1_49 ec53021_3195_1_1254

@[reducible] noncomputable def ec53021_3195_1_1270 :
    Nat :=
  ec53021_3195_1_49 ec53021_3195_1_1255

@[reducible] noncomputable def ec53021_3195_1_1273 :
    Nat :=
  ec53021_3195_1_49 ec53021_3195_1_1266

@[reducible] noncomputable def ec53021_3195_1_1275 :
    Nat :=
  ec53021_3195_1_6 ec53021_3195_1_1265

@[reducible] noncomputable def ec53021_3195_1_1277 :
    Nat :=
  Nat.add ec53021_3195_1_888 ec53021_3195_1_937

@[reducible] noncomputable def ec53021_3195_1_1281 :
    Nat :=
  Nat.add ec53021_3195_1_872 ec53021_3195_1_933

@[reducible] noncomputable def ec53021_3195_1_1286 :
    Nat :=
  Nat.add ec53021_3195_1_930 ec53021_3195_1_897

@[reducible] noncomputable def ec53021_3195_1_1290 :
    Nat :=
  Nat.add ec53021_3195_1_957 ec53021_3195_1_892

@[reducible] noncomputable def ec53021_3195_1_1291 :
    Nat :=
  Nat.add ec53021_3195_1_1044 ec53021_3195_1_803

@[reducible] noncomputable def ec53021_3195_1_1292 :
    Nat :=
  Nat.add ec53021_3195_1_1098 ec53021_3195_1_712

@[reducible] noncomputable def ec53021_3195_1_1296 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1050)) ec53021_3195_1_1281

@[reducible] noncomputable def ec53021_3195_1_1298 :
    Nat :=
  Nat.add ec53021_3195_1_669 ec53021_3195_1_1127

@[reducible] noncomputable def ec53021_3195_1_1300 :
    Nat :=
  ec53021_3195_1_49 ec53021_3195_1_1286

@[reducible] noncomputable def ec53021_3195_1_1304 :
    Nat :=
  ec53021_3195_1_1 ec53021_3195_1_1290

@[reducible] noncomputable def ec53021_3195_1_1309 :
    Nat :=
  ec53021_3195_1_49 ec53021_3195_1_1298

@[reducible] noncomputable def ec53021_3195_1_1315 :
    Nat :=
  Nat.add ec53021_3195_1_898 ec53021_3195_1_1031

@[reducible] noncomputable def ec53021_3195_1_1332 :
    Nat :=
  Nat.add ec53021_3195_1_867 ec53021_3195_1_1082

@[reducible] noncomputable def ec53021_3195_1_1334 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19199)) ec53021_3195_1_1315

@[reducible] noncomputable def ec53021_3195_1_1336 :
    Nat :=
  Nat.add ec53021_3195_1_985 ec53021_3195_1_997

@[reducible] noncomputable def ec53021_3195_1_1339 :
    Nat :=
  Nat.add ec53021_3195_1_1051 ec53021_3195_1_925

@[reducible] noncomputable def ec53021_3195_1_1343 :
    Nat :=
  ec53021_3195_1_1 ec53021_3195_1_1339

@[reducible] noncomputable def ec53021_3195_1_1345 :
    Nat :=
  Nat.add ec53021_3195_1_1103 ec53021_3195_1_931

@[reducible] noncomputable def ec53021_3195_1_1347 :
    Nat :=
  Nat.add ec53021_3195_1_989 ec53021_3195_1_1067

@[reducible] noncomputable def ec53021_3195_1_1348 :
    Nat :=
  Nat.add ec53021_3195_1_999 ec53021_3195_1_1056

@[reducible] noncomputable def ec53021_3195_1_1350 :
    Nat :=
  ec53021_3195_1_1 ec53021_3195_1_1348

@[reducible] noncomputable def ec53021_3195_1_1351 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9599)) ec53021_3195_1_1347

@[reducible] noncomputable def ec53021_3195_1_1352 :
    Nat :=
  Nat.add ec53021_3195_1_1124 ec53021_3195_1_985

@[reducible] noncomputable def ec53021_3195_1_1356 :
    Nat :=
  Nat.add ec53021_3195_1_899 ec53021_3195_1_1178

@[reducible] noncomputable def ec53021_3195_1_1357 :
    Nat :=
  Nat.add ec53021_3195_1_1099 ec53021_3195_1_1050

@[reducible] noncomputable def ec53021_3195_1_1358 :
    Nat :=
  ec53021_3195_1_51 ec53021_3195_1_1352

@[reducible] noncomputable def ec53021_3195_1_1360 :
    Nat :=
  ec53021_3195_1_1 ec53021_3195_1_1357

@[reducible] noncomputable def ec53021_3195_1_1361 :
    Nat :=
  ec53021_3195_1_49 ec53021_3195_1_1356

@[reducible] noncomputable def ec53021_3195_1_1362 :
    Nat :=
  Nat.add ec53021_3195_1_932 ec53021_3195_1_1190

@[reducible] noncomputable def ec53021_3195_1_1365 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 149)) ec53021_3195_1_1362

@[reducible] noncomputable def ec53021_3195_1_1366 :
    Nat :=
  Nat.add ec53021_3195_1_710 ec53021_3195_1_1300

@[reducible] noncomputable def ec53021_3195_1_1368 :
    Nat :=
  Nat.add ec53021_3195_1_1054 ec53021_3195_1_1159

theorem ec53021_3195_1_1381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec53021_3195_1_1232 P r) (ec53021_3195_1_962 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_1232 P r) (ec53021_3195_1_962 P r)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53021_3195_1_1232 P r) (ec53021_3195_1_962 P r)

@[reducible] noncomputable def ec53021_3195_1_1384 :
    Nat :=
  Nat.add ec53021_3195_1_1138 ec53021_3195_1_1131

@[reducible] noncomputable def ec53021_3195_1_1386 :
    Nat :=
  Nat.add ec53021_3195_1_1169 ec53021_3195_1_1089

@[reducible] noncomputable def ec53021_3195_1_1391 :
    Nat :=
  ec53021_3195_1_51 ec53021_3195_1_1384

@[reducible] noncomputable def ec53021_3195_1_1392 :
    Nat :=
  ec53021_3195_1_1 ec53021_3195_1_1386

@[reducible] noncomputable def ec53021_3195_1_1394 :
    Nat :=
  Nat.add ec53021_3195_1_1187 ec53021_3195_1_1085

@[reducible] noncomputable def ec53021_3195_1_1409 :
    Nat :=
  ec53021_3195_1_1 ec53021_3195_1_1394

@[reducible] noncomputable def ec53021_3195_1_1415 :
    Nat :=
  Nat.add ec53021_3195_1_1207 ec53021_3195_1_1150

@[reducible] noncomputable def ec53021_3195_1_1416 :
    Nat :=
  Nat.add ec53021_3195_1_1196 ec53021_3195_1_1158

@[reducible] noncomputable def ec53021_3195_1_1423 :
    Nat :=
  Nat.add ec53021_3195_1_1167 ec53021_3195_1_1188

@[reducible] noncomputable def ec53021_3195_1_1429 :
    Nat :=
  Nat.add ec53021_3195_1_1120 ec53021_3195_1_1247

@[reducible] noncomputable def ec53021_3195_1_1431 :
    Nat :=
  ec53021_3195_1_51 ec53021_3195_1_1416

@[reducible] noncomputable def ec53021_3195_1_1434 :
    Nat :=
  Nat.add ec53021_3195_1_1162 ec53021_3195_1_1248

@[reducible] noncomputable def ec53021_3195_1_1435 :
    Nat :=
  Nat.add ec53021_3195_1_1277 ec53021_3195_1_1118

@[reducible] noncomputable def ec53021_3195_1_1436 :
    Nat :=
  Nat.add ec53021_3195_1_951 ec53021_3195_1_1336

@[reducible] noncomputable def ec53021_3195_1_1437 :
    Nat :=
  Nat.add ec53021_3195_1_1343 ec53021_3195_1_908

theorem ec53021_3195_1_1439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec53021_3195_1_62 (ec53021_3195_1_943 P) ec53021_3195_1_2 (ec53021_3195_1_277 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 260) ec53021_3195_1_62 (ec53021_3195_1_943 P) ec53021_3195_1_2 (ec53021_3195_1_738 P) (ec53021_3195_1_277 P) (ec53021_3195_1_1040 P)

@[reducible] noncomputable def ec53021_3195_1_1443 :
    Nat :=
  ec53021_3195_1_1 ec53021_3195_1_1436

@[reducible] noncomputable def ec53021_3195_1_1444 :
    Nat :=
  ec53021_3195_1_1 ec53021_3195_1_1435

@[reducible] noncomputable def ec53021_3195_1_1449 :
    Nat :=
  Nat.add ec53021_3195_1_1226 ec53021_3195_1_1275

@[reducible] noncomputable def ec53021_3195_1_1457 :
    Nat :=
  Nat.add ec53021_3195_1_1119 ec53021_3195_1_1345

@[reducible] noncomputable def ec53021_3195_1_1458 :
    Nat :=
  ec53021_3195_1_1 ec53021_3195_1_1457

theorem ec53021_3195_1_1461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r)

theorem ec53021_3195_1_1472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r) ec53021_3195_1_155 (ec53021_3195_1_1451 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r)

theorem ec53021_3195_1_1475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r) ec53021_3195_1_144 (ec53021_3195_1_1453 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r)

@[reducible] noncomputable def ec53021_3195_1_1485 :
    Nat :=
  Nat.add ec53021_3195_1_1309 ec53021_3195_1_1273

@[reducible] noncomputable def ec53021_3195_1_1490 :
    Nat :=
  Nat.add ec53021_3195_1_1126 ec53021_3195_1_1366

@[reducible] noncomputable def ec53021_3195_1_1494 :
    Nat :=
  Nat.add ec53021_3195_1_1368 ec53021_3195_1_1140

@[reducible] noncomputable def ec53021_3195_1_1496 :
    Nat :=
  ec53021_3195_1_51 ec53021_3195_1_1494

@[reducible] noncomputable def ec53021_3195_1_1497 :
    Nat :=
  Nat.add ec53021_3195_1_1234 ec53021_3195_1_1361

@[reducible] noncomputable def ec53021_3195_1_1503 :
    Nat :=
  Nat.add ec53021_3195_1_1078 ec53021_3195_1_1429

@[reducible] noncomputable def ec53021_3195_1_1504 :
    Nat :=
  Nat.add ec53021_3195_1_1096 ec53021_3195_1_1423

@[reducible] noncomputable def ec53021_3195_1_1505 :
    Nat :=
  ec53021_3195_1_1 ec53021_3195_1_1504

@[reducible] noncomputable def ec53021_3195_1_1506 :
    Nat :=
  Nat.add ec53021_3195_1_1296 ec53021_3195_1_1360

@[reducible] noncomputable def ec53021_3195_1_1509 :
    Nat :=
  Nat.add ec53021_3195_1_1350 ec53021_3195_1_1334

@[reducible] noncomputable def ec53021_3195_1_1520 :
    Nat :=
  Nat.add ec53021_3195_1_1270 ec53021_3195_1_1434

@[reducible] noncomputable def ec53021_3195_1_1523 :
    Nat :=
  Nat.add ec53021_3195_1_1365 ec53021_3195_1_1358

@[reducible] noncomputable def ec53021_3195_1_1528 :
    Nat :=
  Nat.add ec53021_3195_1_1267 ec53021_3195_1_1449

@[reducible] noncomputable def ec53021_3195_1_1533 :
    Nat :=
  Nat.add ec53021_3195_1_1180 ec53021_3195_1_1485

@[reducible] noncomputable def ec53021_3195_1_1537 :
    Nat :=
  Nat.add ec53021_3195_1_1351 ec53021_3195_1_1443

@[reducible] noncomputable def ec53021_3195_1_1544 :
    Nat :=
  Nat.add ec53021_3195_1_1392 ec53021_3195_1_1409

@[reducible] noncomputable def ec53021_3195_1_1547 :
    Nat :=
  Nat.add ec53021_3195_1_1208 ec53021_3195_1_1497

@[reducible] noncomputable def ec53021_3195_1_1556 :
    Nat :=
  Nat.add ec53021_3195_1_1304 ec53021_3195_1_1509

theorem ec53021_3195_1_1561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53021_3195_1_214 (ec53021_3195_1_1558 P r) ec53021_3195_1_214 (ec53021_3195_1_1558 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec53021_3195_1_214 (ec53021_3195_1_1558 P r)

theorem ec53021_3195_1_1563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53021_3195_1_214 (ec53021_3195_1_1558 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53021_3195_1_214 (ec53021_3195_1_1558 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_214 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec53021_3195_1_214 (ec53021_3195_1_1558 P r)

theorem ec53021_3195_1_1564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53021_3195_1_214 (ec53021_3195_1_1558 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53021_3195_1_214 (ec53021_3195_1_1558 P r) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec53021_3195_1_214 (ec53021_3195_1_1558 P r)

theorem ec53021_3195_1_1565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53021_3195_1_214 (ec53021_3195_1_1558 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53021_3195_1_214 (ec53021_3195_1_1558 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_214 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec53021_3195_1_214 (ec53021_3195_1_1558 P r)

theorem ec53021_3195_1_1566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1562 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1562 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1562 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1562 P r)

@[reducible] noncomputable def ec53021_3195_1_1571 :
    Nat :=
  Nat.add ec53021_3195_1_1444 ec53021_3195_1_1458

@[reducible] noncomputable def ec53021_3195_1_1572 :
    Nat :=
  Nat.add ec53021_3195_1_1292 ec53021_3195_1_1520

@[reducible] noncomputable def ec53021_3195_1_1573 :
    Nat :=
  Nat.add ec53021_3195_1_1391 ec53021_3195_1_1496

@[reducible] noncomputable def ec53021_3195_1_1598 :
    Nat :=
  Nat.add ec53021_3195_1_1437 ec53021_3195_1_1506

theorem ec53021_3195_1_1601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r) ec53021_3195_1_288 (ec53021_3195_1_1599 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r)

theorem ec53021_3195_1_1602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r)

theorem ec53021_3195_1_1603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_288 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r)

theorem ec53021_3195_1_1606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1605 P r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1605 P r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1605 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_3195_1_1605 P r)

theorem ec53021_3195_1_1608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1605 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1605 P r) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1605 P r) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_1605 P r)

theorem ec53021_3195_1_1609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1605 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1605 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_1605 P r)

theorem ec53021_3195_1_1610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1605 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1605 P r) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1605 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_3195_1_1605 P r)

@[reducible] noncomputable def ec53021_3195_1_1612 :
    Nat :=
  Nat.add ec53021_3195_1_1431 ec53021_3195_1_1523

@[reducible] noncomputable def ec53021_3195_1_1616 :
    Nat :=
  Nat.add ec53021_3195_1_1415 ec53021_3195_1_1533

@[reducible] noncomputable def ec53021_3195_1_1666 :
    Nat :=
  Nat.add ec53021_3195_1_1490 ec53021_3195_1_1528

@[reducible] noncomputable def ec53021_3195_1_1673 :
    Nat :=
  Nat.add ec53021_3195_1_1503 ec53021_3195_1_1547

theorem ec53021_3195_1_1678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954395800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954395800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954395800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_590 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r)

theorem ec53021_3195_1_1679 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954395800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954395800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954395800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r)

theorem ec53021_3195_1_1680 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r) ec53021_3195_1_590 (ec53021_3195_1_1676 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r)

theorem ec53021_3195_1_1681 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 241785163922925834954395800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 241785163922925834954395800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 241785163922925834954395800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_590 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r)

theorem ec53021_3195_1_1683 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1682 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1682 P r) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3195_1_1682 P r)

theorem ec53021_3195_1_1684 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3195_1_1682 P r)

theorem ec53021_3195_1_1685 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1682 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1682 P r) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_1682 P r)

theorem ec53021_3195_1_1686 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1682 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1682 P r) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_3195_1_1682 P r)

theorem ec53021_3195_1_1687 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1682 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1682 P r) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_3195_1_1682 P r)

theorem ec53021_3195_1_1688 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1682 P r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1682 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53021_3195_1_1682 P r)

theorem ec53021_3195_1_1689 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1682 P r)

theorem ec53021_3195_1_1690 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1682 P r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1682 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3195_1_1682 P r)

theorem ec53021_3195_1_1691 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1682 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1682 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_1682 P r)

theorem ec53021_3195_1_1694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r) ec53021_3195_1_71 (ec53021_3195_1_1258 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1461 P r ec53021_3195_1_71 (ec53021_3195_1_1232 P r) (ec53021_3195_1_1258 P r) (ec53021_3195_1_1475 P r)

@[reducible] noncomputable def ec53021_3195_1_1697 :
    Nat :=
  Nat.add ec53021_3195_1_1505 ec53021_3195_1_1571

@[reducible] noncomputable def ec53021_3195_1_1702 :
    Nat :=
  Nat.add ec53021_3195_1_1544 ec53021_3195_1_1556

theorem ec53021_3195_1_1711 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910325600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910325600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r)

theorem ec53021_3195_1_1712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910325600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910325600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_554 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r)

theorem ec53021_3195_1_1713 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910325600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910325600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_554 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r)

theorem ec53021_3195_1_1714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r) ec53021_3195_1_554 (ec53021_3195_1_1710 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r)

theorem ec53021_3195_1_1716 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3195_1_1715 P r)

theorem ec53021_3195_1_1717 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3195_1_1715 P r)

theorem ec53021_3195_1_1718 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1715 P r)

theorem ec53021_3195_1_1719 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_3195_1_1715 P r)

theorem ec53021_3195_1_1720 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3195_1_1715 P r)

theorem ec53021_3195_1_1721 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_3195_1_1715 P r)

theorem ec53021_3195_1_1722 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_1715 P r)

theorem ec53021_3195_1_1723 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_1715 P r)

@[reducible] noncomputable def ec53021_3195_1_1725 :
    Nat :=
  Nat.add ec53021_3195_1_1573 ec53021_3195_1_1612

theorem ec53021_3195_1_1727 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)

theorem ec53021_3195_1_1728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_824 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)

theorem ec53021_3195_1_1729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)

theorem ec53021_3195_1_1730 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_824 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)

theorem ec53021_3195_1_1732 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3195_1_1731 P r)

theorem ec53021_3195_1_1733 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_3195_1_1731 P r)

theorem ec53021_3195_1_1734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_3195_1_1731 P r)

theorem ec53021_3195_1_1735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_3195_1_1731 P r)

theorem ec53021_3195_1_1736 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1731 P r)

theorem ec53021_3195_1_1739 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3195_1_1731 P r)

theorem ec53021_3195_1_1740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_3195_1_1731 P r)

theorem ec53021_3195_1_1741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3195_1_1731 P r)

theorem ec53021_3195_1_1749 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) ec53021_3195_1_549 ec53021_3195_1_902 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53021_3195_1_549) (Nat.mul n ec53021_3195_1_902) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1732 P r ec53021_3195_1_549 ec53021_3195_1_902

@[reducible] noncomputable def ec53021_3195_1_1750 :
    Nat :=
  Nat.add ec53021_3195_1_1537 ec53021_3195_1_1697

@[reducible] noncomputable def ec53021_3195_1_1753 :
    Nat :=
  Nat.add ec53021_3195_1_1598 ec53021_3195_1_1702

theorem ec53021_3195_1_1754 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53021_3195_1_214 (ec53021_3195_1_1558 P r)) (ec53021_3195_1_1232 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_214 ec53021_3195_1_167) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1565 P r ec53021_3195_1_167 (ec53021_3195_1_1232 P r) (ec53021_3195_1_1512 P r) (ec53021_3195_1_1561 P r)

theorem ec53021_3195_1_1755 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53021_3195_1_214 (ec53021_3195_1_1558 P r) ec53021_3195_1_167 (ec53021_3195_1_1512 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1564 P r ec53021_3195_1_167 (ec53021_3195_1_1232 P r) (ec53021_3195_1_1512 P r) (ec53021_3195_1_1561 P r)

theorem ec53021_3195_1_1759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r) ec53021_3195_1_213 (ec53021_3195_1_1552 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1602 P r ec53021_3195_1_213 (ec53021_3195_1_1232 P r) (ec53021_3195_1_1552 P r) (ec53021_3195_1_1601 P r)

theorem ec53021_3195_1_1760 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_3195_1_996 P) (ec53021_3195_1_972 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53021_3195_1_535 P) (ec53021_3195_1_579 P) (ec53021_3195_1_548 P) (ec53021_3195_1_996 P) (ec53021_3195_1_972 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53021_3195_1_665 P (ec53021_3195_1_579 P)) (ec53021_3195_1_996 P) (ec53021_3195_1_1129 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53021_3195_1_535 P) (ec53021_3195_1_579 P) (ec53021_3195_1_752 P) (ec53021_3195_1_813 P) (ec53021_3195_1_1129 P) (ec53021_3195_1_559 P) (ec53021_3195_1_599 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53021_3195_1_579 P) (ec53021_3195_1_752 P) ec53021_3195_1_113 (ec53021_3195_1_752 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53021_3195_1_752 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53021_3195_1_579 P) (ec53021_3195_1_535 P) (ec53021_3195_1_813 P) (ec53021_3195_1_752 P) (ec53021_3195_1_1129 P) (ec53021_3195_1_599 P) (ec53021_3195_1_559 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53021_3195_1_579 P) ec53021_3195_1_113 (ec53021_3195_1_752 P) (ec53021_3195_1_752 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53021_3195_1_752 P))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.neg (ec53021_3195_1_535 P) (ec53021_3195_1_541 P) (ec53021_3195_1_964 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53021_3195_1_964 P))) (ec53021_3195_1_543 P)

theorem ec53021_3195_1_1765 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3195_1_631 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec53021_3195_1_77 ec53021_3195_1_871 (Nat.add ec53021_3195_1_377 ec53021_3195_1_525) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3195_1_631 (nat_lit 0) (ec53021_3195_1_121 ec53021_3195_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53021_3195_1_967) (ec53021_3195_1_968 ec53021_3195_1_26 ec53021_3195_1_631 ec53021_3195_1_316 ec53021_3195_1_969) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_3195_1_967 ec53021_3195_1_377 ec53021_3195_1_525 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_3195_1_967 ec53021_3195_1_232 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_3195_1_967 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3195_1_113 (nat_lit 0) ec53021_3195_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53021_3195_1_967) (ec53021_3195_1_970 (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53021_3195_1_1404) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_3195_1_967 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec53021_3195_1_113) ec53021_3195_1_631 ec53021_3195_1_243 ec53021_3195_1_217 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_3195_1_967 ec53021_3195_1_113 ec53021_3195_1_134 (nat_lit 1000000) (ec53021_3195_1_968 (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53021_3195_1_1404)) (ec53021_3195_1_970 ec53021_3195_1_26 ec53021_3195_1_631 ec53021_3195_1_316 ec53021_3195_1_969) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53021_3195_1_631 ec53021_3195_1_113 Bool.false (nat_lit 1000000) (nat_lit 0) ec53021_3195_1_581)))

theorem ec53021_3195_1_1766 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3195_1_91 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3195_1_631 (ec53021_3195_1_91 P) ec53021_3195_1_1765 (ec53021_3195_1_667 P)

theorem ec53021_3195_1_1768 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_91 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_9 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53021_3195_1_91 P) (ec53021_3195_1_9 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s_hi P) (ec53021_3195_1_1766 P)

theorem ec53021_3195_1_1769 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3195_1_9 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3195_1_91 P) (ec53021_3195_1_9 P) (ec53021_3195_1_1766 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s_hi P)

theorem ec53021_3195_1_1770 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) ec53021_3195_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3195_1_447 P).1 (ec53021_3195_1_1769 P)

theorem ec53021_3195_1_1771 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) ec53021_3195_1_93) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3195_1_449 P).1 (ec53021_3195_1_1769 P)

theorem ec53021_3195_1_1772 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) ec53021_3195_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3195_1_446 P).1 (ec53021_3195_1_1769 P)

theorem ec53021_3195_1_1773 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53021_3195_1_214 (ec53021_3195_1_1558 P r) ec53021_3195_1_68 (ec53021_3195_1_1251 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1564 P r ec53021_3195_1_68 (ec53021_3195_1_1389 P r) (ec53021_3195_1_1251 P r) (ec53021_3195_1_1755 P r)

theorem ec53021_3195_1_1774 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_996 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_590 ec53021_3195_1_546) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1678 P r ec53021_3195_1_546 (ec53021_3195_1_996 P) (ec53021_3195_1_1621 P r) (ec53021_3195_1_1680 P r)

theorem ec53021_3195_1_1775 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r) ec53021_3195_1_546 (ec53021_3195_1_1621 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1679 P r ec53021_3195_1_546 (ec53021_3195_1_996 P) (ec53021_3195_1_1621 P r) (ec53021_3195_1_1680 P r)

@[reducible] noncomputable def ec53021_3195_1_1776 :
    Nat :=
  Nat.add ec53021_3195_1_1725 ec53021_3195_1_1750

theorem ec53021_3195_1_1779 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r) ec53021_3195_1_142 (ec53021_3195_1_1414 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1602 P r ec53021_3195_1_142 (ec53021_3195_1_1389 P r) (ec53021_3195_1_1414 P r) (ec53021_3195_1_1759 P r)

theorem ec53021_3195_1_1780 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53021_3195_1_214 (ec53021_3195_1_1558 P r) ec53021_3195_1_46 (ec53021_3195_1_1013 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1564 P r ec53021_3195_1_46 (ec53021_3195_1_595 P) (ec53021_3195_1_1013 P r) (ec53021_3195_1_1773 P r)

theorem ec53021_3195_1_1781 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r) ec53021_3195_1_524 (ec53021_3195_1_1703 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1711 P r ec53021_3195_1_524 (ec53021_3195_1_996 P) (ec53021_3195_1_1703 P r) (ec53021_3195_1_1714 P r)

theorem ec53021_3195_1_1782 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_996 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_554 ec53021_3195_1_524) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1713 P r ec53021_3195_1_524 (ec53021_3195_1_996 P) (ec53021_3195_1_1703 P r) (ec53021_3195_1_1714 P r)

theorem ec53021_3195_1_1786 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) ec53021_3195_1_802 (ec53021_3195_1_1706 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1727 P r ec53021_3195_1_802 (ec53021_3195_1_570 P) (ec53021_3195_1_1706 P r) (ec53021_3195_1_1729 P r)

theorem ec53021_3195_1_1788 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r)) (ec53021_3195_1_1009 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_288 ec53021_3195_1_66) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1603 P r ec53021_3195_1_66 (ec53021_3195_1_1009 P) (ec53021_3195_1_1257 P r) (ec53021_3195_1_1779 P r)

theorem ec53021_3195_1_1789 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r) ec53021_3195_1_66 (ec53021_3195_1_1257 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1602 P r ec53021_3195_1_66 (ec53021_3195_1_1009 P) (ec53021_3195_1_1257 P r) (ec53021_3195_1_1779 P r)

theorem ec53021_3195_1_1790 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r) ec53021_3195_1_517 (ec53021_3195_1_1578 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1679 P r ec53021_3195_1_517 (ec53021_3195_1_1038 P) (ec53021_3195_1_1578 P r) (ec53021_3195_1_1775 P r)

theorem ec53021_3195_1_1794 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r) ec53021_3195_1_44 (ec53021_3195_1_1015 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1602 P r ec53021_3195_1_44 (ec53021_3195_1_595 P) (ec53021_3195_1_1015 P r) (ec53021_3195_1_1789 P r)

theorem ec53021_3195_1_1796 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_535 P) (ec53021_3195_1_541 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_535 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_541 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3195_1_894 P).2.2.2.2.2.2.2.2.2.2.1 ((ec53021_3195_1_894 P).1 (ec53021_3195_1_1770 P) (ec53021_3195_1_1772 P))

theorem ec53021_3195_1_1797 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r)) (ec53021_3195_1_962 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_288 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1603 P r (nat_lit 1) (ec53021_3195_1_962 P r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) (ec53021_3195_1_1794 P r)

theorem ec53021_3195_1_1798 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r) ec53021_3195_1_491 (ec53021_3195_1_1554 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1679 P r ec53021_3195_1_491 (ec53021_3195_1_575 P) (ec53021_3195_1_1554 P r) (ec53021_3195_1_1790 P r)

theorem ec53021_3195_1_1799 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r) ec53021_3195_1_505 (ec53021_3195_1_1692 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1711 P r ec53021_3195_1_505 (ec53021_3195_1_1038 P) (ec53021_3195_1_1692 P r) (ec53021_3195_1_1781 P r)

theorem ec53021_3195_1_1803 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) ec53021_3195_1_774 (ec53021_3195_1_1704 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1727 P r ec53021_3195_1_774 ec53021_3195_1_56 (ec53021_3195_1_1704 P r) (ec53021_3195_1_1786 P r)

theorem ec53021_3195_1_1807 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r) ec53021_3195_1_465 (ec53021_3195_1_1529 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1679 P r ec53021_3195_1_465 (ec53021_3195_1_633 P) (ec53021_3195_1_1529 P r) (ec53021_3195_1_1798 P r)

theorem ec53021_3195_1_1812 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_778 P) (ec53021_3195_1_50 P r)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ (ec53021_3195_1_856 P r).1 ((ec53021_3195_1_761 P).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 260) ec53021_3195_1_62 (ec53021_3195_1_943 P) (Nat.add ec53021_3195_1_376 ec53021_3195_1_523) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3195_1_738 P) (nat_lit 0) (ec53021_3195_1_119 ec53021_3195_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53021_3195_1_1036 P)) (ec53021_3195_1_1027 P ec53021_3195_1_2 (ec53021_3195_1_738 P) (ec53021_3195_1_277 P) (ec53021_3195_1_1040 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1036 P) ec53021_3195_1_376 ec53021_3195_1_523 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3195_1_1036 P) ec53021_3195_1_219 Bool.true (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_1036 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3195_1_91 P) (nat_lit 0) ec53021_3195_1_162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_3195_1_1036 P)) (ec53021_3195_1_1025 P (nat_lit 1) (ec53021_3195_1_91 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260)) (ec53021_3195_1_1439 P)) (ec53021_3195_1_1766 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3195_1_1036 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec53021_3195_1_91 P)) (ec53021_3195_1_738 P) ec53021_3195_1_255 ec53021_3195_1_226 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_1036 P) (ec53021_3195_1_91 P) ec53021_3195_1_131 (nat_lit 64) (ec53021_3195_1_1027 P (nat_lit 1) (ec53021_3195_1_91 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260)) (ec53021_3195_1_1439 P))) (ec53021_3195_1_1025 P ec53021_3195_1_2 (ec53021_3195_1_738 P) (ec53021_3195_1_277 P) (ec53021_3195_1_1040 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53021_3195_1_738 P) (ec53021_3195_1_91 P) Bool.false (nat_lit 64) (nat_lit 0) (ec53021_3195_1_708 P)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3195_1_537 P) (ec53021_3195_1_50 P r) (ec53021_3195_1_1771 P) (ec53021_3195_1_14 P r))

theorem ec53021_3195_1_1814 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r) ec53021_3195_1_474 (ec53021_3195_1_1669 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1711 P r ec53021_3195_1_474 (ec53021_3195_1_909 P r) (ec53021_3195_1_1669 P r) (ec53021_3195_1_1799 P r)

theorem ec53021_3195_1_1818 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) ec53021_3195_1_725 (ec53021_3195_1_1698 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1727 P r ec53021_3195_1_725 (ec53021_3195_1_560 P) (ec53021_3195_1_1698 P r) (ec53021_3195_1_1803 P r)

theorem ec53021_3195_1_1819 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r) ec53021_3195_1_399 (ec53021_3195_1_1495 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1679 P r ec53021_3195_1_399 (ec53021_3195_1_964 P) (ec53021_3195_1_1495 P r) (ec53021_3195_1_1807 P r)

theorem ec53021_3195_1_1825 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r) ec53021_3195_1_346 (ec53021_3195_1_1383 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1679 P r ec53021_3195_1_346 (ec53021_3195_1_980 P r) (ec53021_3195_1_1383 P) (ec53021_3195_1_1819 P r)

theorem ec53021_3195_1_1827 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r) ec53021_3195_1_438 (ec53021_3195_1_1613 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1711 P r ec53021_3195_1_438 (ec53021_3195_1_964 P) (ec53021_3195_1_1613 P r) (ec53021_3195_1_1814 P r)

theorem ec53021_3195_1_1835 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) ec53021_3195_1_695 (ec53021_3195_1_1677 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1727 P r ec53021_3195_1_695 ec53021_3195_1_53 (ec53021_3195_1_1677 P r) (ec53021_3195_1_1818 P r)

theorem ec53021_3195_1_1837 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r) ec53021_3195_1_237 (ec53021_3195_1_1310 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1679 P r ec53021_3195_1_237 ec53021_3195_1_549 (ec53021_3195_1_1310 P) (ec53021_3195_1_1825 P r)

theorem ec53021_3195_1_1841 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r) ec53021_3195_1_301 (ec53021_3195_1_1575 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1711 P r ec53021_3195_1_301 (ec53021_3195_1_950 P r) (ec53021_3195_1_1575 P r) (ec53021_3195_1_1827 P r)

theorem ec53021_3195_1_1842 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r) ec53021_3195_1_156 (ec53021_3195_1_1146 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1679 P r ec53021_3195_1_156 (ec53021_3195_1_536 P) (ec53021_3195_1_1146 P) (ec53021_3195_1_1837 P r)

theorem ec53021_3195_1_1845 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) ec53021_3195_1_660 (ec53021_3195_1_1671 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1727 P r ec53021_3195_1_660 ec53021_3195_1_54 (ec53021_3195_1_1671 P r) (ec53021_3195_1_1835 P r)

theorem ec53021_3195_1_1846 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r) ec53021_3195_1_90 (ec53021_3195_1_846 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1679 P r ec53021_3195_1_90 (ec53021_3195_1_535 P) (ec53021_3195_1_846 P) (ec53021_3195_1_1842 P r)

theorem ec53021_3195_1_1849 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r) ec53021_3195_1_268 (ec53021_3195_1_1539 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1711 P r ec53021_3195_1_268 (ec53021_3195_1_980 P r) (ec53021_3195_1_1539 P r) (ec53021_3195_1_1841 P r)

theorem ec53021_3195_1_1850 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r) ec53021_3195_1_38 ec53021_3195_1_371 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1679 P r ec53021_3195_1_38 (ec53021_3195_1_579 P) ec53021_3195_1_371 (ec53021_3195_1_1846 P r)

theorem ec53021_3195_1_1857 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r)) ec53021_3195_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_590 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1681 P r (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 241785163922925834954395800)) (ec53021_3195_1_1850 P r)

theorem ec53021_3195_1_1858 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) ec53021_3195_1_625 (ec53021_3195_1_1620 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1727 P r ec53021_3195_1_625 ec53021_3195_1_657 (ec53021_3195_1_1620 P r) (ec53021_3195_1_1845 P r)

theorem ec53021_3195_1_1859 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r) ec53021_3195_1_150 (ec53021_3195_1_1522 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1711 P r ec53021_3195_1_150 ec53021_3195_1_549 (ec53021_3195_1_1522 P r) (ec53021_3195_1_1849 P r)

theorem ec53021_3195_1_1860 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec53021_3195_1_549) (Nat.mul (nat_lit 1) ec53021_3195_1_691) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1720 P r ec53021_3195_1_549 ec53021_3195_1_691 (nat_lit 1) (ec53021_3195_1_1712 P r ec53021_3195_1_150 ec53021_3195_1_549 (ec53021_3195_1_1522 P r) (ec53021_3195_1_1849 P r))

theorem ec53021_3195_1_1861 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r) ec53021_3195_1_92 (ec53021_3195_1_1440 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1711 P r ec53021_3195_1_92 (ec53021_3195_1_1245 P r) (ec53021_3195_1_1440 P r) (ec53021_3195_1_1859 P r)

theorem ec53021_3195_1_1862 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) ec53021_3195_1_589 (ec53021_3195_1_1579 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1727 P r ec53021_3195_1_589 (ec53021_3195_1_947 P r) (ec53021_3195_1_1579 P r) (ec53021_3195_1_1858 P r)

theorem ec53021_3195_1_1864 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) ec53021_3195_1_199 ec53021_3195_1_651 → @LT.lt.{0} Real Real.instLT ec53021_3195_1_591 ec53021_3195_1_199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_719 ec53021_3195_1_651) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1723 P r ec53021_3195_1_591 ec53021_3195_1_199 ec53021_3195_1_719 ec53021_3195_1_651 (ec53021_3195_1_1722 P r ec53021_3195_1_549 ec53021_3195_1_699 (nat_lit 100) (ec53021_3195_1_1713 P r ec53021_3195_1_150 ec53021_3195_1_549 (ec53021_3195_1_1522 P r) (ec53021_3195_1_1849 P r)))

theorem ec53021_3195_1_1869 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (ec53021_3195_1_980 P r) (ec53021_3195_1_633 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_786 ec53021_3195_1_859) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1686 P r (ec53021_3195_1_980 P r) (ec53021_3195_1_633 P) ec53021_3195_1_786 ec53021_3195_1_859 (ec53021_3195_1_1678 P r ec53021_3195_1_346 (ec53021_3195_1_980 P r) (ec53021_3195_1_1383 P) (ec53021_3195_1_1819 P r)) (ec53021_3195_1_1681 P r ec53021_3195_1_465 (ec53021_3195_1_633 P) (ec53021_3195_1_1529 P r) (ec53021_3195_1_1798 P r))

theorem ec53021_3195_1_1872 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r)) ec53021_3195_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_554 ec53021_3195_1_11) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1712 P r ec53021_3195_1_11 ec53021_3195_1_113 (ec53021_3195_1_1413 P r) (ec53021_3195_1_1861 P r)

theorem ec53021_3195_1_1873 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r) ec53021_3195_1_11 (ec53021_3195_1_1413 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1711 P r ec53021_3195_1_11 ec53021_3195_1_113 (ec53021_3195_1_1413 P r) (ec53021_3195_1_1861 P r)

theorem ec53021_3195_1_1875 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) ec53021_3195_1_582 ec53021_3195_1_740 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_1245 P r) ec53021_3195_1_582) (Nat.add ec53021_3195_1_641 ec53021_3195_1_740) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1719 P r (ec53021_3195_1_1245 P r) ec53021_3195_1_582 ec53021_3195_1_641 ec53021_3195_1_740 (ec53021_3195_1_1712 P r ec53021_3195_1_92 (ec53021_3195_1_1245 P r) (ec53021_3195_1_1440 P r) (ec53021_3195_1_1859 P r))

theorem ec53021_3195_1_1879 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_787 ec53021_3195_1_884) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1717 P r (ec53021_3195_1_972 P) (ec53021_3195_1_996 P) ec53021_3195_1_787 ec53021_3195_1_884 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53021_3195_1_1715 P r) (ec53021_3195_1_964 P) ec53021_3195_1_787 (ec53021_3195_1_1712 P r ec53021_3195_1_438 (ec53021_3195_1_964 P) (ec53021_3195_1_1613 P r) (ec53021_3195_1_1814 P r))) (ec53021_3195_1_1712 P r ec53021_3195_1_524 (ec53021_3195_1_996 P) (ec53021_3195_1_1703 P r) (ec53021_3195_1_1714 P r)) (ec53021_3195_1_1760 P)

theorem ec53021_3195_1_1881 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) (ec53021_3195_1_993 P r ec53021_3195_1_582) ec53021_3195_1_1127 → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_1245 P r) (ec53021_3195_1_993 P r ec53021_3195_1_582) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_669 ec53021_3195_1_1127) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1723 P r (ec53021_3195_1_1245 P r) (ec53021_3195_1_993 P r ec53021_3195_1_582) ec53021_3195_1_669 ec53021_3195_1_1127 (ec53021_3195_1_1713 P r ec53021_3195_1_92 (ec53021_3195_1_1245 P r) (ec53021_3195_1_1440 P r) (ec53021_3195_1_1859 P r))

theorem ec53021_3195_1_1882 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (ec53021_3195_1_1194 P) ec53021_3195_1_1345 → @LE.le.{0} Real Real.instLE (ec53021_3195_1_947 P r) (ec53021_3195_1_1194 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1119 ec53021_3195_1_1345) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1734 P r (ec53021_3195_1_947 P r) (ec53021_3195_1_1194 P) ec53021_3195_1_1119 ec53021_3195_1_1345 (ec53021_3195_1_1730 P r ec53021_3195_1_589 (ec53021_3195_1_947 P r) (ec53021_3195_1_1579 P r) (ec53021_3195_1_1858 P r))

theorem ec53021_3195_1_1883 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) ec53021_3195_1_1300 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_710 ec53021_3195_1_1300) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1689 P r ec53021_3195_1_710 ec53021_3195_1_1300 Bool.true Bool.false (ec53021_3195_1_1684 P r ec53021_3195_1_646 Bool.true (nat_lit 60446290980731458735308729) (ec53021_3195_1_1685 P r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3195_1_113 (nat_lit 0) ec53021_3195_1_612 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_3195_1_1682 P r)) (ec53021_3195_1_1857 P r) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec53021_3195_1_1884 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_988 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_824 ec53021_3195_1_558) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1730 P r ec53021_3195_1_558 (ec53021_3195_1_988 P) (ec53021_3195_1_1538 P r) (ec53021_3195_1_1862 P r)

theorem ec53021_3195_1_1885 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) (ec53021_3195_1_988 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_824 ec53021_3195_1_558) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1728 P r ec53021_3195_1_558 (ec53021_3195_1_988 P) (ec53021_3195_1_1538 P r) (ec53021_3195_1_1862 P r)

theorem ec53021_3195_1_1886 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) ec53021_3195_1_558 (ec53021_3195_1_1538 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1727 P r ec53021_3195_1_558 (ec53021_3195_1_988 P) (ec53021_3195_1_1538 P r) (ec53021_3195_1_1862 P r)

theorem ec53021_3195_1_1887 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_3195_1_575 P) (ec53021_3195_1_555 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_889 ec53021_3195_1_718) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1687 P r (ec53021_3195_1_575 P) (ec53021_3195_1_555 P) ec53021_3195_1_889 ec53021_3195_1_718 (ec53021_3195_1_1678 P r ec53021_3195_1_491 (ec53021_3195_1_575 P) (ec53021_3195_1_1554 P r) (ec53021_3195_1_1790 P r)) (ec53021_3195_1_1678 P r ec53021_3195_1_156 (ec53021_3195_1_536 P) (ec53021_3195_1_1146 P) (ec53021_3195_1_1837 P r))

theorem ec53021_3195_1_1888 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_889 ec53021_3195_1_718) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1887 P r (ec53021_3195_1_542 P)

theorem ec53021_3195_1_1897 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec53021_3195_1_113) (Nat.mul (nat_lit 70) ec53021_3195_1_620) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1720 P r ec53021_3195_1_113 ec53021_3195_1_620 (nat_lit 70) (ec53021_3195_1_1872 P r)

theorem ec53021_3195_1_1898 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r)) (ec53021_3195_1_1395 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_554 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1712 P r (nat_lit 1) (ec53021_3195_1_1395 P r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3689348814741910325600)) (ec53021_3195_1_1873 P r)

theorem ec53021_3195_1_1899 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_1395 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_554 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1713 P r (nat_lit 1) (ec53021_3195_1_1395 P r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3689348814741910325600)) (ec53021_3195_1_1873 P r)

theorem ec53021_3195_1_1900 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_3195_1_1228) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1716 P r ec53021_3195_1_1228 Bool.false (nat_lit 99) (ec53021_3195_1_1879 P r)

theorem ec53021_3195_1_1904 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.mul (Nat.succ (nat_lit 49)) ec53021_3195_1_1186) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1684 P r ec53021_3195_1_1186 Bool.false (nat_lit 49) (ec53021_3195_1_1888 P r)

theorem ec53021_3195_1_1913 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) ec53021_3195_1_582 ec53021_3195_1_931 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_988 P) ec53021_3195_1_582) (Nat.add ec53021_3195_1_1103 ec53021_3195_1_931) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1733 P r (ec53021_3195_1_988 P) ec53021_3195_1_582 ec53021_3195_1_1103 ec53021_3195_1_931 (ec53021_3195_1_1885 P r)

theorem ec53021_3195_1_1915 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) ec53021_3195_1_526 (ec53021_3195_1_1525 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1727 P r ec53021_3195_1_526 (ec53021_3195_1_75 P) (ec53021_3195_1_1525 P r) (ec53021_3195_1_1886 P r)

theorem ec53021_3195_1_1916 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) (ec53021_3195_1_75 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_824 ec53021_3195_1_526) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1728 P r ec53021_3195_1_526 (ec53021_3195_1_75 P) (ec53021_3195_1_1525 P r) (ec53021_3195_1_1886 P r)

theorem ec53021_3195_1_1918 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (ec53021_3195_1_928 P) ec53021_3195_1_1423 → @Eq.{1} Real (ec53021_3195_1_988 P) (ec53021_3195_1_928 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1096 ec53021_3195_1_1423) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1735 P r (ec53021_3195_1_988 P) (ec53021_3195_1_928 P) ec53021_3195_1_1096 ec53021_3195_1_1423 (ec53021_3195_1_1884 P r)

theorem ec53021_3195_1_1919 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3195_1_113 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add (nat_lit 0) ec53021_3195_1_620) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1723 P r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3195_1_113 (nat_lit 0) ec53021_3195_1_620 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_3195_1_1715 P r)) (ec53021_3195_1_1872 P r)

theorem ec53021_3195_1_1920 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add (nat_lit 0) ec53021_3195_1_620) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1919 P r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec53021_3195_1_1926 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) ec53021_3195_1_1275 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_1226 ec53021_3195_1_1275) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1689 P r ec53021_3195_1_1226 ec53021_3195_1_1275 Bool.false Bool.false (ec53021_3195_1_1904 P r)

theorem ec53021_3195_1_1927 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_3195_1_950 P r) (ec53021_3195_1_926 P r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_769 ec53021_3195_1_815) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1721 P r (ec53021_3195_1_950 P r) (ec53021_3195_1_926 P r) ec53021_3195_1_769 ec53021_3195_1_815 (ec53021_3195_1_1713 P r ec53021_3195_1_301 (ec53021_3195_1_950 P r) (ec53021_3195_1_1575 P r) (ec53021_3195_1_1827 P r)) (ec53021_3195_1_1713 P r ec53021_3195_1_474 (ec53021_3195_1_909 P r) (ec53021_3195_1_1669 P r) (ec53021_3195_1_1799 P r))

theorem ec53021_3195_1_1934 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_1245 P r) ec53021_3195_1_582) ec53021_3195_1_1086 → @LE.le.{0} Real Real.instLE (ec53021_3195_1_1395 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_1245 P r) ec53021_3195_1_582) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_573 ec53021_3195_1_1086) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_3195_1_1715 P r) (ec53021_3195_1_1395 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_1245 P r) ec53021_3195_1_582) ec53021_3195_1_573 ec53021_3195_1_1086 (ec53021_3195_1_1899 P r)

theorem ec53021_3195_1_1936 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3689348814741910325600) ec53021_3195_1_554 (Nat.add (Nat.add ec53021_3195_1_1572 ec53021_3195_1_1616) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec53021_3195_1_784) (ec53021_3195_1_567 ec53021_3195_1_474))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r)) (Nat.add ec53021_3195_1_1572 ec53021_3195_1_1616) s → @LE.le.{0} Real Real.instLE (ec53021_3195_1_909 P r) (ec53021_3195_1_975 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r) (Nat.add ec53021_3195_1_1572 ec53021_3195_1_1616) (ec53021_3195_1_909 P r) (ec53021_3195_1_975 P) (ec53021_3195_1_567 ec53021_3195_1_474) (Nat.mul (nat_lit 2) ec53021_3195_1_784) (ec53021_3195_1_1712 P r ec53021_3195_1_474 (ec53021_3195_1_909 P r) (ec53021_3195_1_1669 P r) (ec53021_3195_1_1799 P r)) (ec53021_3195_1_1722 P r (ec53021_3195_1_964 P) ec53021_3195_1_784 (nat_lit 2) (ec53021_3195_1_1713 P r ec53021_3195_1_438 (ec53021_3195_1_964 P) (ec53021_3195_1_1613 P r) (ec53021_3195_1_1814 P r)))

theorem ec53021_3195_1_1937 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3689348814741910325600) ec53021_3195_1_554 (Nat.add (Nat.add ec53021_3195_1_1572 ec53021_3195_1_1616) (Nat.mul (Nat.succ (nat_lit 49)) (Nat.add (Nat.mul (nat_lit 2) ec53021_3195_1_784) (ec53021_3195_1_567 ec53021_3195_1_474))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r)) (Nat.add ec53021_3195_1_1572 ec53021_3195_1_1616) s → @LE.le.{0} Real Real.instLE (ec53021_3195_1_909 P r) (ec53021_3195_1_975 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1936 P r (nat_lit 49)

theorem ec53021_3195_1_1938 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r)) (Nat.add ec53021_3195_1_1572 ec53021_3195_1_1616) s → @LE.le.{0} Real Real.instLE (ec53021_3195_1_909 P r) (ec53021_3195_1_975 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1937 P r (@Eq.refl.{1} Bool Bool.true)

theorem ec53021_3195_1_1939 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r)) (Nat.add ec53021_3195_1_1572 ec53021_3195_1_1616) Bool.true → @LE.le.{0} Real Real.instLE (ec53021_3195_1_909 P r) (ec53021_3195_1_975 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1938 P r Bool.true

theorem ec53021_3195_1_1946 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.mul (Nat.succ (nat_lit 922337203685477580729)) ec53021_3195_1_643) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1716 P r ec53021_3195_1_643 Bool.true (nat_lit 922337203685477580729) (ec53021_3195_1_1920 P r)

theorem ec53021_3195_1_1948 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) ec53021_3195_1_498 (ec53021_3195_1_1500 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1727 P r ec53021_3195_1_498 (ec53021_3195_1_563 P) (ec53021_3195_1_1500 P r) (ec53021_3195_1_1915 P r)

theorem ec53021_3195_1_1955 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1682 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_980 P r) ec53021_3195_1_585) (Nat.add ec53021_3195_1_805 ec53021_3195_1_798) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_3195_1_1682 P r) (ec53021_3195_1_980 P r) ec53021_3195_1_585 ec53021_3195_1_805 ec53021_3195_1_798 (ec53021_3195_1_1681 P r ec53021_3195_1_346 (ec53021_3195_1_980 P r) (ec53021_3195_1_1383 P) (ec53021_3195_1_1819 P r)) (ec53021_3195_1_1690 P r ec53021_3195_1_549 ec53021_3195_1_763 (nat_lit 2) (ec53021_3195_1_1681 P r ec53021_3195_1_237 ec53021_3195_1_549 (ec53021_3195_1_1310 P) (ec53021_3195_1_1825 P r)))

theorem ec53021_3195_1_1957 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_769 ec53021_3195_1_815) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1927 P r (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53021_3195_1_778 P) (ec53021_3195_1_109 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_50 P r)) (ec53021_3195_1_950 P r) (ec53021_3195_1_926 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53021_3195_1_879 P (ec53021_3195_1_109 P r)) (ec53021_3195_1_950 P r) (ec53021_3195_1_1108 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53021_3195_1_778 P) (ec53021_3195_1_109 P r) (ec53021_3195_1_963 P) (ec53021_3195_1_528 P r) (ec53021_3195_1_1108 P r) (ec53021_3195_1_791 P) (ec53021_3195_1_145 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53021_3195_1_109 P r) (ec53021_3195_1_963 P) ec53021_3195_1_113 (ec53021_3195_1_963 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53021_3195_1_963 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53021_3195_1_109 P r) (ec53021_3195_1_778 P) (ec53021_3195_1_528 P r) (ec53021_3195_1_963 P) (ec53021_3195_1_1108 P r) (ec53021_3195_1_145 P r) (ec53021_3195_1_791 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53021_3195_1_109 P r) ec53021_3195_1_113 (ec53021_3195_1_963 P) (ec53021_3195_1_963 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53021_3195_1_963 P))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.neg (ec53021_3195_1_778 P) (ec53021_3195_1_50 P r) (ec53021_3195_1_909 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53021_3195_1_909 P r))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec53021_3195_1_50 P r)))

theorem ec53021_3195_1_1968 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) ec53021_3195_1_482 (ec53021_3195_1_1481 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1727 P r ec53021_3195_1_482 ec53021_3195_1_55 (ec53021_3195_1_1481 P r) (ec53021_3195_1_1948 P r)

theorem ec53021_3195_1_1975 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.mul (Nat.succ (nat_lit 49)) ec53021_3195_1_1176) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1716 P r ec53021_3195_1_1176 Bool.false (nat_lit 49) (ec53021_3195_1_1957 P r)

theorem ec53021_3195_1_1990 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) ec53021_3195_1_385 (ec53021_3195_1_1445 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1727 P r ec53021_3195_1_385 ec53021_3195_1_57 (ec53021_3195_1_1445 P r) (ec53021_3195_1_1968 P r)

theorem ec53021_3195_1_1991 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) ec53021_3195_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_824 ec53021_3195_1_385) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1728 P r ec53021_3195_1_385 ec53021_3195_1_57 (ec53021_3195_1_1445 P r) (ec53021_3195_1_1968 P r)

theorem ec53021_3195_1_1994 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) ec53021_3195_1_1150 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_1207 ec53021_3195_1_1150) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1718 P r ec53021_3195_1_1207 ec53021_3195_1_1150 Bool.false Bool.true (ec53021_3195_1_1975 P r)

theorem ec53021_3195_1_2005 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_3195_1_980 P r) (ec53021_3195_1_950 P r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_737 ec53021_3195_1_773) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1721 P r (ec53021_3195_1_980 P r) (ec53021_3195_1_950 P r) ec53021_3195_1_737 ec53021_3195_1_773 (ec53021_3195_1_1713 P r ec53021_3195_1_268 (ec53021_3195_1_980 P r) (ec53021_3195_1_1539 P r) (ec53021_3195_1_1841 P r)) (ec53021_3195_1_1712 P r ec53021_3195_1_301 (ec53021_3195_1_950 P r) (ec53021_3195_1_1575 P r) (ec53021_3195_1_1827 P r))

theorem ec53021_3195_1_2007 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_737 ec53021_3195_1_773) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2005 P r (ec53021_3195_1_959 P r).2

theorem ec53021_3195_1_2010 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) (ec53021_3195_1_138 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_824 ec53021_3195_1_298) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1728 P r ec53021_3195_1_298 (ec53021_3195_1_138 P) (ec53021_3195_1_1410 P r) (ec53021_3195_1_1990 P r)

theorem ec53021_3195_1_2011 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) ec53021_3195_1_298 (ec53021_3195_1_1410 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1727 P r ec53021_3195_1_298 (ec53021_3195_1_138 P) (ec53021_3195_1_1410 P r) (ec53021_3195_1_1990 P r)

theorem ec53021_3195_1_2012 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_138 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_824 ec53021_3195_1_298) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1730 P r ec53021_3195_1_298 (ec53021_3195_1_138 P) (ec53021_3195_1_1410 P r) (ec53021_3195_1_1990 P r)

theorem ec53021_3195_1_2014 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT (ec53021_3195_1_1038 P) (ec53021_3195_1_1395 P r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_858 ec53021_3195_1_572) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1723 P r (ec53021_3195_1_1038 P) (ec53021_3195_1_1395 P r) ec53021_3195_1_858 ec53021_3195_1_572 (ec53021_3195_1_1713 P r ec53021_3195_1_505 (ec53021_3195_1_1038 P) (ec53021_3195_1_1692 P r) (ec53021_3195_1_1781 P r)) (ec53021_3195_1_1898 P r)

theorem ec53021_3195_1_2015 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1562 P r) (Nat.add ec53021_3195_1_938 ec53021_3195_1_1101) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1566 P r ec53021_3195_1_938 ec53021_3195_1_1101 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_3195_1_1562 P r) (ec53021_3195_1_1389 P r) (ec53021_3195_1_1380 P r) ec53021_3195_1_457 ec53021_3195_1_703 (ec53021_3195_1_1563 P r ec53021_3195_1_68 (ec53021_3195_1_1389 P r) (ec53021_3195_1_1251 P r) (ec53021_3195_1_1755 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_3195_1_1562 P r) (ec53021_3195_1_1232 P r) (ec53021_3195_1_962 P r) ec53021_3195_1_490 ec53021_3195_1_353 (ec53021_3195_1_1754 P r) (ec53021_3195_1_1565 P r (nat_lit 1) (ec53021_3195_1_962 P r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec53021_3195_1_1780 P r))) (ec53021_3195_1_1381 P r)) (ec53021_3195_1_1566 P r ec53021_3195_1_906 ec53021_3195_1_455 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3195_1_1562 P r) (ec53021_3195_1_1182 P r) (ec53021_3195_1_1232 P r) ec53021_3195_1_622 ec53021_3195_1_490 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_3195_1_1562 P r) (ec53021_3195_1_962 P r) (ec53021_3195_1_595 P) ec53021_3195_1_293 ec53021_3195_1_394 (ec53021_3195_1_1563 P r (nat_lit 1) (ec53021_3195_1_962 P r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec53021_3195_1_1780 P r)) (ec53021_3195_1_1563 P r ec53021_3195_1_46 (ec53021_3195_1_595 P) (ec53021_3195_1_1013 P r) (ec53021_3195_1_1773 P r))) (ec53021_3195_1_1754 P r) (ec53021_3195_1_1183 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_1562 P r) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3195_1_595 P) (nat_lit 0) ec53021_3195_1_436 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_3195_1_1562 P r)) (ec53021_3195_1_1565 P r ec53021_3195_1_46 (ec53021_3195_1_595 P) (ec53021_3195_1_1013 P r) (ec53021_3195_1_1773 P r)) (ec53021_3195_1_604 P)))

theorem ec53021_3195_1_2025 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_710 ec53021_3195_1_1300) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1883 P r (ec53021_3195_1_1684 P r ec53021_3195_1_1286 Bool.false (nat_lit 49) (ec53021_3195_1_1683 P r (ec53021_3195_1_996 P) (ec53021_3195_1_1038 P) ec53021_3195_1_930 ec53021_3195_1_897 (ec53021_3195_1_1774 P r) (ec53021_3195_1_1681 P r ec53021_3195_1_517 (ec53021_3195_1_1038 P) (ec53021_3195_1_1578 P r) (ec53021_3195_1_1775 P r)) (ec53021_3195_1_1010 P)))

theorem ec53021_3195_1_2026 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.mul (Nat.succ (nat_lit 49)) ec53021_3195_1_1136) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1716 P r ec53021_3195_1_1136 Bool.false (nat_lit 49) (ec53021_3195_1_2007 P r)

theorem ec53021_3195_1_2029 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (ec53021_3195_1_1038 P) (ec53021_3195_1_993 P r ec53021_3195_1_585) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_899 ec53021_3195_1_1178) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1686 P r (ec53021_3195_1_1038 P) (ec53021_3195_1_993 P r ec53021_3195_1_585) ec53021_3195_1_899 ec53021_3195_1_1178 (ec53021_3195_1_1678 P r ec53021_3195_1_517 (ec53021_3195_1_1038 P) (ec53021_3195_1_1578 P r) (ec53021_3195_1_1775 P r)) (ec53021_3195_1_1955 P r)

theorem ec53021_3195_1_2031 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (ec53021_3195_1_75 P) ec53021_3195_1_1067 → @LE.le.{0} Real Real.instLE (ec53021_3195_1_138 P) (ec53021_3195_1_75 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_989 ec53021_3195_1_1067) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1734 P r (ec53021_3195_1_138 P) (ec53021_3195_1_75 P) ec53021_3195_1_989 ec53021_3195_1_1067 (ec53021_3195_1_2012 P r)

theorem ec53021_3195_1_2033 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) ec53021_3195_1_246 (ec53021_3195_1_1308 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1727 P r ec53021_3195_1_246 (ec53021_3195_1_775 P) (ec53021_3195_1_1308 P r) (ec53021_3195_1_2011 P r)

theorem ec53021_3195_1_2034 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_775 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_824 ec53021_3195_1_246) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1730 P r ec53021_3195_1_246 (ec53021_3195_1_775 P) (ec53021_3195_1_1308 P r) (ec53021_3195_1_2011 P r)

theorem ec53021_3195_1_2038 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT ec53021_3195_1_591 ec53021_3195_1_199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_801 ec53021_3195_1_640) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1685 P r ec53021_3195_1_591 ec53021_3195_1_199 ec53021_3195_1_801 ec53021_3195_1_640 (ec53021_3195_1_1691 P r ec53021_3195_1_549 ec53021_3195_1_750 (nat_lit 100) (ec53021_3195_1_1678 P r ec53021_3195_1_237 ec53021_3195_1_549 (ec53021_3195_1_1310 P) (ec53021_3195_1_1825 P r))) (ec53021_3195_1_1690 P r ec53021_3195_1_113 ec53021_3195_1_612 (nat_lit 70) (ec53021_3195_1_1857 P r))

theorem ec53021_3195_1_2039 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_801 ec53021_3195_1_640) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2038 P r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec53021_3195_1_2046 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) ec53021_3195_1_1248 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_1162 ec53021_3195_1_1248) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1718 P r ec53021_3195_1_1162 ec53021_3195_1_1248 Bool.false Bool.false (ec53021_3195_1_2026 P r)

theorem ec53021_3195_1_2051 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_70 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_824 ec53021_3195_1_154) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1730 P r ec53021_3195_1_154 (ec53021_3195_1_70 P r) (ec53021_3195_1_1243 P) (ec53021_3195_1_2033 P r)

theorem ec53021_3195_1_2052 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) ec53021_3195_1_154 (ec53021_3195_1_1243 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1727 P r ec53021_3195_1_154 (ec53021_3195_1_70 P r) (ec53021_3195_1_1243 P) (ec53021_3195_1_2033 P r)

theorem ec53021_3195_1_2054 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) ec53021_3195_1_1366 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_1126 ec53021_3195_1_1366) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1689 P r ec53021_3195_1_1126 ec53021_3195_1_1366 Bool.true Bool.true (ec53021_3195_1_2039 P r)

theorem ec53021_3195_1_2056 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_138 P) ec53021_3195_1_57) ec53021_3195_1_1336 → @Eq.{1} Real (ec53021_3195_1_775 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_138 P) ec53021_3195_1_57) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_951 ec53021_3195_1_1336) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1735 P r (ec53021_3195_1_775 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_138 P) ec53021_3195_1_57) ec53021_3195_1_951 ec53021_3195_1_1336 (ec53021_3195_1_2034 P r)

theorem ec53021_3195_1_2066 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) ec53021_3195_1_80 (ec53021_3195_1_1018 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1727 P r ec53021_3195_1_80 ec53021_3195_1_549 (ec53021_3195_1_1018 P) (ec53021_3195_1_2052 P r)

theorem ec53021_3195_1_2068 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) ec53021_3195_1_549 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_824 ec53021_3195_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1728 P r ec53021_3195_1_80 ec53021_3195_1_549 (ec53021_3195_1_1018 P) (ec53021_3195_1_2052 P r)

theorem ec53021_3195_1_2069 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_980 P r) ec53021_3195_1_582) (Nat.add ec53021_3195_1_733 ec53021_3195_1_740) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1719 P r (ec53021_3195_1_980 P r) ec53021_3195_1_582 ec53021_3195_1_733 ec53021_3195_1_740 (ec53021_3195_1_1712 P r ec53021_3195_1_268 (ec53021_3195_1_980 P r) (ec53021_3195_1_1539 P r) (ec53021_3195_1_1841 P r)) (ec53021_3195_1_1860 P r)

theorem ec53021_3195_1_2081 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_812 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_824 ec53021_3195_1_8) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1730 P r ec53021_3195_1_8 (ec53021_3195_1_812 P) ec53021_3195_1_290 (ec53021_3195_1_2066 P r)

theorem ec53021_3195_1_2084 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec53021_3195_1_549) (Nat.mul (nat_lit 1) ec53021_3195_1_902) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1749 P r (nat_lit 1) (ec53021_3195_1_2068 P r)

theorem ec53021_3195_1_2089 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (ec53021_3195_1_1389 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53021_3195_1_1232 P r)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 20) ec53021_3195_1_214 (ec53021_3195_1_1558 P r) (Nat.add ec53021_3195_1_938 ec53021_3195_1_1101) (ec53021_3195_1_1389 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53021_3195_1_1232 P r)) (ec53021_3195_1_284 ec53021_3195_1_68) (Nat.mul (nat_lit 2) ec53021_3195_1_510) (ec53021_3195_1_1565 P r ec53021_3195_1_68 (ec53021_3195_1_1389 P r) (ec53021_3195_1_1251 P r) (ec53021_3195_1_1755 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_1562 P r) (ec53021_3195_1_1232 P r) ec53021_3195_1_510 (nat_lit 2) (ec53021_3195_1_1563 P r ec53021_3195_1_167 (ec53021_3195_1_1232 P r) (ec53021_3195_1_1512 P r) (ec53021_3195_1_1561 P r))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec53021_3195_1_2015 P r)

theorem ec53021_3195_1_2097 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_70 P r)) ec53021_3195_1_937 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_812 P) (ec53021_3195_1_70 P r))) (Nat.add ec53021_3195_1_888 ec53021_3195_1_937) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1740 P r (ec53021_3195_1_812 P) (ec53021_3195_1_70 P r) ec53021_3195_1_888 ec53021_3195_1_937 (ec53021_3195_1_2081 P r)

theorem ec53021_3195_1_2099 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_3195_1_988 P) (ec53021_3195_1_928 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1096 ec53021_3195_1_1423) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1918 P r (ec53021_3195_1_1733 P r (ec53021_3195_1_560 P) (ec53021_3195_1_570 P) ec53021_3195_1_1167 ec53021_3195_1_1188 (ec53021_3195_1_1728 P r ec53021_3195_1_725 (ec53021_3195_1_560 P) (ec53021_3195_1_1698 P r) (ec53021_3195_1_1803 P r)) (ec53021_3195_1_1728 P r ec53021_3195_1_802 (ec53021_3195_1_570 P) (ec53021_3195_1_1706 P r) (ec53021_3195_1_1729 P r)))

theorem ec53021_3195_1_2100 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_1245 P r) ec53021_3195_1_582) (Nat.add ec53021_3195_1_641 ec53021_3195_1_740) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1875 P r (ec53021_3195_1_1860 P r)

theorem ec53021_3195_1_2110 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT ec53021_3195_1_591 ec53021_3195_1_199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_719 ec53021_3195_1_651) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1864 P r (ec53021_3195_1_1897 P r)

theorem ec53021_3195_1_2111 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_719 ec53021_3195_1_651) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2110 P r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec53021_3195_1_2113 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_1226 ec53021_3195_1_1275) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1926 P r (ec53021_3195_1_1684 P r ec53021_3195_1_1265 Bool.false (nat_lit 99) (ec53021_3195_1_1683 P r (ec53021_3195_1_972 P) (ec53021_3195_1_996 P) ec53021_3195_1_830 ec53021_3195_1_923 (ec53021_3195_1_1688 P r (ec53021_3195_1_964 P) ec53021_3195_1_830 (ec53021_3195_1_1681 P r ec53021_3195_1_399 (ec53021_3195_1_964 P) (ec53021_3195_1_1495 P r) (ec53021_3195_1_1807 P r))) (ec53021_3195_1_1681 P r ec53021_3195_1_546 (ec53021_3195_1_996 P) (ec53021_3195_1_1621 P r) (ec53021_3195_1_1680 P r)) (ec53021_3195_1_1760 P)))

theorem ec53021_3195_1_2124 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) ec53021_3195_1_712 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_1098 ec53021_3195_1_712) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1718 P r ec53021_3195_1_1098 ec53021_3195_1_712 Bool.true Bool.true (ec53021_3195_1_2111 P r)

theorem ec53021_3195_1_2127 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1096 ec53021_3195_1_1423) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2099 P r (ec53021_3195_1_1796 P)

theorem ec53021_3195_1_2131 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.mul (Nat.succ (nat_lit 3199)) ec53021_3195_1_1504) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1741 P r ec53021_3195_1_1504 Bool.false (nat_lit 3199) (ec53021_3195_1_2127 P r)

theorem ec53021_3195_1_2141 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) ec53021_3195_1_1571 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1505 ec53021_3195_1_1571) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1736 P r ec53021_3195_1_1505 ec53021_3195_1_1571 Bool.false Bool.false (ec53021_3195_1_2131 P r)

theorem ec53021_3195_1_2164 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (ec53021_3195_1_138 P) (ec53021_3195_1_75 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_989 ec53021_3195_1_1067) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2031 P r (ec53021_3195_1_1916 P r)

theorem ec53021_3195_1_2165 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_1162 ec53021_3195_1_1248) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2046 P r (ec53021_3195_1_1900 P r)

theorem ec53021_3195_1_2167 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT (ec53021_3195_1_1245 P r) (ec53021_3195_1_993 P r ec53021_3195_1_582) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_669 ec53021_3195_1_1127) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1881 P r (ec53021_3195_1_2069 P r)

theorem ec53021_3195_1_2174 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_989 ec53021_3195_1_1067) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2164 P r (ec53021_3195_1_1768 P)

theorem ec53021_3195_1_2184 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.mul (Nat.succ (nat_lit 9599)) ec53021_3195_1_1347) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1741 P r ec53021_3195_1_1347 Bool.false (nat_lit 9599) (ec53021_3195_1_2174 P r)

theorem ec53021_3195_1_2185 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_988 P) ec53021_3195_1_582) (Nat.add ec53021_3195_1_1103 ec53021_3195_1_931) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1913 P r (ec53021_3195_1_2084 P r)

theorem ec53021_3195_1_2192 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_1267 ec53021_3195_1_1449) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1689 P r ec53021_3195_1_1267 ec53021_3195_1_1449 Bool.false Bool.false (ec53021_3195_1_1684 P r ec53021_3195_1_1254 Bool.false (nat_lit 49) (ec53021_3195_1_1687 P r (ec53021_3195_1_633 P) (ec53021_3195_1_575 P) ec53021_3195_1_849 ec53021_3195_1_876 (ec53021_3195_1_1678 P r ec53021_3195_1_465 (ec53021_3195_1_633 P) (ec53021_3195_1_1529 P r) (ec53021_3195_1_1798 P r)) (ec53021_3195_1_1681 P r ec53021_3195_1_491 (ec53021_3195_1_575 P) (ec53021_3195_1_1554 P r) (ec53021_3195_1_1790 P r)) (ec53021_3195_1_603 P))) (ec53021_3195_1_2113 P r)

theorem ec53021_3195_1_2193 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) ec53021_3195_1_1443 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1351 ec53021_3195_1_1443) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1736 P r ec53021_3195_1_1351 ec53021_3195_1_1443 Bool.false Bool.false (ec53021_3195_1_2184 P r)

theorem ec53021_3195_1_2197 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (ec53021_3195_1_1395 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_1245 P r) ec53021_3195_1_582) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_573 ec53021_3195_1_1086) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1934 P r (ec53021_3195_1_2100 P r)

theorem ec53021_3195_1_2206 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_1126 ec53021_3195_1_1366) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2054 P r (ec53021_3195_1_2025 P r)

theorem ec53021_3195_1_2214 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) ec53021_3195_1_1528 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_1490 ec53021_3195_1_1528) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1689 P r ec53021_3195_1_1490 ec53021_3195_1_1528 Bool.true Bool.false (ec53021_3195_1_2206 P r)

theorem ec53021_3195_1_2217 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_1098 ec53021_3195_1_712) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2124 P r (ec53021_3195_1_1946 P r)

theorem ec53021_3195_1_2220 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) ec53021_3195_1_1520 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_1292 ec53021_3195_1_1520) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1718 P r ec53021_3195_1_1292 ec53021_3195_1_1520 Bool.true Bool.false (ec53021_3195_1_2217 P r)

theorem ec53021_3195_1_2221 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_1270 ec53021_3195_1_1434) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1718 P r ec53021_3195_1_1270 ec53021_3195_1_1434 Bool.false Bool.false (ec53021_3195_1_1716 P r ec53021_3195_1_1255 Bool.false (nat_lit 49) (ec53021_3195_1_1717 P r (ec53021_3195_1_996 P) (ec53021_3195_1_1038 P) ec53021_3195_1_886 ec53021_3195_1_860 (ec53021_3195_1_1782 P r) (ec53021_3195_1_1712 P r ec53021_3195_1_505 (ec53021_3195_1_1038 P) (ec53021_3195_1_1692 P r) (ec53021_3195_1_1781 P r)) (ec53021_3195_1_1010 P))) (ec53021_3195_1_2165 P r)

theorem ec53021_3195_1_2225 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_812 P) (ec53021_3195_1_70 P r))) (Nat.add ec53021_3195_1_888 ec53021_3195_1_937) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2097 P r (ec53021_3195_1_2051 P r)

theorem ec53021_3195_1_2230 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (ec53021_3195_1_947 P r) ec53021_3195_1_1118 → @Eq.{1} Real (ec53021_3195_1_947 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_812 P) (ec53021_3195_1_70 P r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1277 ec53021_3195_1_1118) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1739 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_812 P) (ec53021_3195_1_70 P r)) (ec53021_3195_1_947 P r) ec53021_3195_1_1277 ec53021_3195_1_1118 (ec53021_3195_1_2225 P r)

theorem ec53021_3195_1_2237 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (ec53021_3195_1_947 P r) (ec53021_3195_1_1194 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1119 ec53021_3195_1_1345) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1882 P r (ec53021_3195_1_2185 P r)

theorem ec53021_3195_1_2247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_3195_1_947 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_812 P) (ec53021_3195_1_70 P r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1277 ec53021_3195_1_1118) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2230 P r (ec53021_3195_1_1728 P r ec53021_3195_1_589 (ec53021_3195_1_947 P r) (ec53021_3195_1_1579 P r) (ec53021_3195_1_1858 P r))

theorem ec53021_3195_1_2255 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1277 ec53021_3195_1_1118) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2247 P r ((ec53021_3195_1_856 P r).2.2.2.2.2.2.2.2.2.2.1 (ec53021_3195_1_1812 P r))

theorem ec53021_3195_1_2256 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.mul (Nat.succ (nat_lit 3199)) ec53021_3195_1_1435) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1741 P r ec53021_3195_1_1435 Bool.false (nat_lit 3199) (ec53021_3195_1_2255 P r)

theorem ec53021_3195_1_2258 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) ec53021_3195_1_1458 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1444 ec53021_3195_1_1458) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1736 P r ec53021_3195_1_1444 ec53021_3195_1_1458 Bool.false Bool.false (ec53021_3195_1_2256 P r)

theorem ec53021_3195_1_2266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_1490 ec53021_3195_1_1528) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2214 P r (ec53021_3195_1_2192 P r)

theorem ec53021_3195_1_2269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) ec53021_3195_1_1673 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_1666 ec53021_3195_1_1673) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1689 P r ec53021_3195_1_1666 ec53021_3195_1_1673 Bool.true Bool.true (ec53021_3195_1_2266 P r)

theorem ec53021_3195_1_2280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_1292 ec53021_3195_1_1520) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2220 P r (ec53021_3195_1_2221 P r)

theorem ec53021_3195_1_2281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) ec53021_3195_1_1616 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_1572 ec53021_3195_1_1616) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1718 P r ec53021_3195_1_1572 ec53021_3195_1_1616 Bool.true Bool.true (ec53021_3195_1_2280 P r)

@[reducible] noncomputable def ec53021_3611_1_68 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_53

theorem ec53021_3611_1_95 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_3611_1_77 P r) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_77 P r) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53021_3611_1_77 P r)

@[reducible] noncomputable def ec53021_3611_1_99 :
    Nat :=
  ec53021_3611_1_68 (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_114 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_87

@[reducible] noncomputable def ec53021_3611_1_128 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_87

@[reducible] noncomputable def ec53021_3611_1_132 :
    Nat :=
  ec53021_3611_1_114 (nat_lit 1)

theorem ec53021_3611_1_136 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53021_3611_1_100) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3611_1_100 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3611_1_100 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec53021_3611_1_100 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3611_1_100 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec53021_3611_1_100

@[reducible] noncomputable def ec53021_3611_1_139 :
    Nat :=
  ec53021_3611_1_128 (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_149 :
    Nat :=
  ec53021_3611_1_68 ec53021_3611_1_26

@[reducible] noncomputable def ec53021_3611_1_162 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_159

@[reducible] noncomputable def ec53021_3611_1_163 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_159

@[reducible] noncomputable def ec53021_3611_1_184 :
    Nat :=
  ec53021_3611_1_114 ec53021_3611_1_28

@[reducible] noncomputable def ec53021_3611_1_185 :
    Nat :=
  ec53021_3611_1_162 (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_186 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3611_1_149

@[reducible] noncomputable def ec53021_3611_1_187 :
    Nat :=
  ec53021_3611_1_163 (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_200 :
    Nat :=
  Nat.mul (nat_lit 3519) ec53021_3611_1_139

@[reducible] noncomputable def ec53021_3611_1_201 :
    Nat :=
  ec53021_3611_1_128 ec53021_3611_1_28

@[reducible] noncomputable def ec53021_3611_1_216 :
    Nat :=
  ec53021_3611_1_162 ec53021_3611_1_7

@[reducible] noncomputable def ec53021_3611_1_221 :
    Nat :=
  ec53021_3611_1_114 ec53021_3611_1_64

@[reducible] noncomputable def ec53021_3611_1_224 :
    Nat :=
  ec53021_3611_1_128 ec53021_3611_1_64

@[reducible] noncomputable def ec53021_3611_1_225 :
    Nat :=
  ec53021_3611_1_163 ec53021_3611_1_7

@[reducible] noncomputable def ec53021_3611_1_228 :
    Nat :=
  Nat.mul (nat_lit 7) ec53021_3611_1_187

@[reducible] noncomputable def ec53021_3611_1_229 :
    Nat :=
  Nat.mul (nat_lit 263925) ec53021_3611_1_185

@[reducible] noncomputable def ec53021_3611_1_231 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3611_1_187

@[reducible] noncomputable def ec53021_3611_1_246 :
    Nat :=
  ec53021_3611_1_162 ec53021_3611_1_57

@[reducible] noncomputable def ec53021_3611_1_247 :
    Nat :=
  ec53021_3611_1_163 ec53021_3611_1_57

@[reducible] noncomputable def ec53021_3611_1_254 :
    Nat :=
  Nat.add ec53021_3611_1_216 (nat_lit 0)

@[reducible] noncomputable def ec53021_3611_1_255 :
    Nat :=
  Nat.mul (nat_lit 300) ec53021_3611_1_224

@[reducible] noncomputable def ec53021_3611_1_257 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3611_1_221

@[reducible] noncomputable def ec53021_3611_1_259 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2610577)) ec53021_3611_1_231

@[reducible] noncomputable def ec53021_3611_1_261 :
    Nat :=
  Nat.mul (nat_lit 10) ec53021_3611_1_246

@[reducible] noncomputable def ec53021_3611_1_266 :
    Nat :=
  ec53021_3611_1_163 ec53021_3611_1_90

@[reducible] noncomputable def ec53021_3611_1_267 :
    Nat :=
  Nat.mul (nat_lit 64) ec53021_3611_1_247

@[reducible] noncomputable def ec53021_3611_1_271 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec53021_3611_1_254

@[reducible] noncomputable def ec53021_3611_1_281 :
    Nat :=
  Nat.mul (nat_lit 64) ec53021_3611_1_266

@[reducible] noncomputable def ec53021_3611_1_325 :
    Nat :=
  Nat.add ec53021_3611_1_255 ec53021_3611_1_184

@[reducible] noncomputable def ec53021_3611_1_326 :
    Nat :=
  Nat.add ec53021_3611_1_200 ec53021_3611_1_257

@[reducible] noncomputable def ec53021_3611_1_350 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec53021_3611_1_326

@[reducible] noncomputable def ec53021_3611_1_352 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_346

@[reducible] noncomputable def ec53021_3611_1_353 :
    Nat :=
  ec53021_3611_1_22 ec53021_3611_1_325

@[reducible] noncomputable def ec53021_3611_1_356 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_346

@[reducible] noncomputable def ec53021_3611_1_358 :
    Nat :=
  ec53021_3611_1_356 (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_359 :
    Nat :=
  Nat.add ec53021_3611_1_261 ec53021_3611_1_228

@[reducible] noncomputable def ec53021_3611_1_360 :
    Nat :=
  ec53021_3611_1_352 (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_377 :
    Nat :=
  ec53021_3611_1_356 ec53021_3611_1_12

@[reducible] noncomputable def ec53021_3611_1_378 :
    Nat :=
  ec53021_3611_1_352 ec53021_3611_1_12

@[reducible] noncomputable def ec53021_3611_1_379 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3611_1_358

@[reducible] noncomputable def ec53021_3611_1_380 :
    Nat :=
  Nat.add ec53021_3611_1_229 ec53021_3611_1_281

@[reducible] noncomputable def ec53021_3611_1_382 :
    Nat :=
  Nat.mul (nat_lit 69) ec53021_3611_1_360

@[reducible] noncomputable def ec53021_3611_1_388 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4095)) ec53021_3611_1_359

@[reducible] noncomputable def ec53021_3611_1_392 :
    Nat :=
  ec53021_3611_1_356 ec53021_3611_1_61

@[reducible] noncomputable def ec53021_3611_1_393 :
    Nat :=
  ec53021_3611_1_352 ec53021_3611_1_61

theorem ec53021_3611_1_396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_3611_1_389 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_389 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53021_3611_1_389 P)

@[reducible] noncomputable def ec53021_3611_1_397 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3789548)) ec53021_3611_1_379

@[reducible] noncomputable def ec53021_3611_1_400 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec53021_3611_1_380

@[reducible] noncomputable def ec53021_3611_1_403 :
    Nat :=
  ec53021_3611_1_352 ec53021_3611_1_86

@[reducible] noncomputable def ec53021_3611_1_407 :
    Nat :=
  ec53021_3611_1_356 ec53021_3611_1_86

@[reducible] noncomputable def ec53021_3611_1_413 :
    Nat :=
  ec53021_3611_1_352 ec53021_3611_1_134

@[reducible] noncomputable def ec53021_3611_1_417 :
    Nat :=
  ec53021_3611_1_356 ec53021_3611_1_134

@[reducible] noncomputable def ec53021_3611_1_425 :
    Nat :=
  Nat.mul (nat_lit 4) ec53021_3611_1_413

@[reducible] noncomputable def ec53021_3611_1_427 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3611_1_417

@[reducible] noncomputable def ec53021_3611_1_430 :
    Nat :=
  ec53021_3611_1_352 ec53021_3611_1_202

@[reducible] noncomputable def ec53021_3611_1_431 :
    Nat :=
  Nat.mul (nat_lit 594) ec53021_3611_1_413

@[reducible] noncomputable def ec53021_3611_1_436 :
    Nat :=
  ec53021_3611_1_356 ec53021_3611_1_202

@[reducible] noncomputable def ec53021_3611_1_445 :
    Nat :=
  ec53021_3611_1_352 ec53021_3611_1_218

@[reducible] noncomputable def ec53021_3611_1_449 :
    Nat :=
  ec53021_3611_1_356 ec53021_3611_1_218

theorem ec53021_3611_1_454 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53021_3611_1_53 ec53021_3611_1_404 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53021_3611_1_53 ec53021_3611_1_404) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_53 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec53021_3611_1_53 ec53021_3611_1_404

theorem ec53021_3611_1_457 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53021_3611_1_53 ec53021_3611_1_404 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53021_3611_1_53 ec53021_3611_1_404) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_53 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec53021_3611_1_53 ec53021_3611_1_404

theorem ec53021_3611_1_458 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53021_3611_1_53 ec53021_3611_1_404 ec53021_3611_1_53 ec53021_3611_1_404 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec53021_3611_1_53 ec53021_3611_1_404

theorem ec53021_3611_1_465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_452 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_452 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3611_1_452 P)

@[reducible] noncomputable def ec53021_3611_1_466 :
    Nat :=
  ec53021_3611_1_352 ec53021_3611_1_252

@[reducible] noncomputable def ec53021_3611_1_467 :
    Nat :=
  ec53021_3611_1_356 ec53021_3611_1_252

theorem ec53021_3611_1_468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_452 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_452 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3611_1_452 P)

theorem ec53021_3611_1_471 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_462 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_462 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_3611_1_462

theorem ec53021_3611_1_472 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_462 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_462 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53021_3611_1_462

@[reducible] noncomputable def ec53021_3611_1_478 :
    Nat :=
  ec53021_3611_1_352 ec53021_3611_1_263

@[reducible] noncomputable def ec53021_3611_1_481 :
    Nat :=
  ec53021_3611_1_356 ec53021_3611_1_263

@[reducible] noncomputable def ec53021_3611_1_482 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_3611_1_466

@[reducible] noncomputable def ec53021_3611_1_483 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3611_1_467

@[reducible] noncomputable def ec53021_3611_1_505 :
    Nat :=
  ec53021_3611_1_352 ec53021_3611_1_276

@[reducible] noncomputable def ec53021_3611_1_507 :
    Nat :=
  ec53021_3611_1_352 ec53021_3611_1_294

@[reducible] noncomputable def ec53021_3611_1_511 :
    Nat :=
  ec53021_3611_1_356 ec53021_3611_1_294

@[reducible] noncomputable def ec53021_3611_1_517 :
    Nat :=
  Nat.mul (nat_lit 214) ec53021_3611_1_511

@[reducible] noncomputable def ec53021_3611_1_520 :
    Nat :=
  Nat.add ec53021_3611_1_271 ec53021_3611_1_388

@[reducible] noncomputable def ec53021_3611_1_525 :
    Nat :=
  Nat.mul (nat_lit 300) ec53021_3611_1_507

@[reducible] noncomputable def ec53021_3611_1_527 :
    Nat :=
  ec53021_3611_1_352 ec53021_3611_1_307

@[reducible] noncomputable def ec53021_3611_1_529 :
    Nat :=
  Nat.add ec53021_3611_1_400 ec53021_3611_1_259

@[reducible] noncomputable def ec53021_3611_1_530 :
    Nat :=
  ec53021_3611_1_356 ec53021_3611_1_307

@[reducible] noncomputable def ec53021_3611_1_543 :
    Nat :=
  ec53021_3611_1_352 ec53021_3611_1_317

@[reducible] noncomputable def ec53021_3611_1_551 :
    Nat :=
  ec53021_3611_1_356 ec53021_3611_1_317

@[reducible] noncomputable def ec53021_3611_1_563 :
    Nat :=
  ec53021_3611_1_352 ec53021_3611_1_331

@[reducible] noncomputable def ec53021_3611_1_573 :
    Nat :=
  ec53021_3611_1_356 ec53021_3611_1_331

theorem ec53021_3611_1_583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec53021_3611_1_87 (ec53021_3611_1_506 P) ec53021_3611_1_87 (ec53021_3611_1_506 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4531024) ec53021_3611_1_87 (ec53021_3611_1_506 P)

theorem ec53021_3611_1_584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec53021_3611_1_87 (ec53021_3611_1_506 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec53021_3611_1_87 (ec53021_3611_1_506 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4531024) ec53021_3611_1_87 (ec53021_3611_1_506 P)

theorem ec53021_3611_1_587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec53021_3611_1_87 (ec53021_3611_1_506 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec53021_3611_1_87 (ec53021_3611_1_506 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_87 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4531024) ec53021_3611_1_87 (ec53021_3611_1_506 P)

theorem ec53021_3611_1_589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec53021_3611_1_87 (ec53021_3611_1_506 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec53021_3611_1_87 (ec53021_3611_1_506 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_87 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4531024) ec53021_3611_1_87 (ec53021_3611_1_506 P)

@[reducible] noncomputable def ec53021_3611_1_590 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_3611_1_563

theorem ec53021_3611_1_595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_591 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_591 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3611_1_591 P)

theorem ec53021_3611_1_596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_591 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_591 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3611_1_591 P)

theorem ec53021_3611_1_597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_591 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_591 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3611_1_591 P)

theorem ec53021_3611_1_632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_625 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_625 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3611_1_625 P)

theorem ec53021_3611_1_636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_625 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_625 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3611_1_625 P)

@[reducible] noncomputable def ec53021_3611_1_653 :
    Nat :=
  Nat.add ec53021_3611_1_382 ec53021_3611_1_427

@[reducible] noncomputable def ec53021_3611_1_655 :
    Nat :=
  Nat.add ec53021_3611_1_430 ec53021_3611_1_377

@[reducible] noncomputable def ec53021_3611_1_659 :
    Nat :=
  ec53021_3611_1_18 ec53021_3611_1_655

@[reducible] noncomputable def ec53021_3611_1_660 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 54920)) ec53021_3611_1_653

@[reducible] noncomputable def ec53021_3611_1_667 :
    Nat :=
  Nat.add ec53021_3611_1_478 ec53021_3611_1_392

@[reducible] noncomputable def ec53021_3611_1_671 :
    Nat :=
  ec53021_3611_1_3 ec53021_3611_1_667

@[reducible] noncomputable def ec53021_3611_1_672 :
    Nat :=
  Nat.add ec53021_3611_1_505 ec53021_3611_1_407

@[reducible] noncomputable def ec53021_3611_1_676 :
    Nat :=
  Nat.add ec53021_3611_1_378 ec53021_3611_1_551

@[reducible] noncomputable def ec53021_3611_1_679 :
    Nat :=
  Nat.add ec53021_3611_1_431 ec53021_3611_1_483

@[reducible] noncomputable def ec53021_3611_1_680 :
    Nat :=
  ec53021_3611_1_3 ec53021_3611_1_672

@[reducible] noncomputable def ec53021_3611_1_684 :
    Nat :=
  Nat.add ec53021_3611_1_482 ec53021_3611_1_449

@[reducible] noncomputable def ec53021_3611_1_686 :
    Nat :=
  ec53021_3611_1_18 ec53021_3611_1_676

@[reducible] noncomputable def ec53021_3611_1_687 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6449)) ec53021_3611_1_679

@[reducible] noncomputable def ec53021_3611_1_693 :
    Nat :=
  ec53021_3611_1_18 ec53021_3611_1_684

theorem ec53021_3611_1_694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec53021_3611_1_159 (ec53021_3611_1_665 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec53021_3611_1_159 (ec53021_3611_1_665 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_159 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10725960) ec53021_3611_1_159 (ec53021_3611_1_665 P)

theorem ec53021_3611_1_695 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec53021_3611_1_159 (ec53021_3611_1_665 P) ec53021_3611_1_159 (ec53021_3611_1_665 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10725960) ec53021_3611_1_159 (ec53021_3611_1_665 P)

theorem ec53021_3611_1_697 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec53021_3611_1_159 (ec53021_3611_1_665 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec53021_3611_1_159 (ec53021_3611_1_665 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10725960) ec53021_3611_1_159 (ec53021_3611_1_665 P)

theorem ec53021_3611_1_698 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec53021_3611_1_159 (ec53021_3611_1_665 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec53021_3611_1_159 (ec53021_3611_1_665 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_159 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10725960) ec53021_3611_1_159 (ec53021_3611_1_665 P)

theorem ec53021_3611_1_701 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_691 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_691 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_691 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3611_1_691 P)

theorem ec53021_3611_1_702 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_691 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_691 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3611_1_691 P)

theorem ec53021_3611_1_703 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_691 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_691 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3611_1_691 P)

theorem ec53021_3611_1_704 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_691 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_691 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3611_1_691 P)

theorem ec53021_3611_1_705 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_691 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_691 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_691 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3611_1_691 P)

@[reducible] noncomputable def ec53021_3611_1_708 :
    Nat :=
  Nat.add ec53021_3611_1_413 ec53021_3611_1_573

@[reducible] noncomputable def ec53021_3611_1_712 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1647999)) ec53021_3611_1_708

@[reducible] noncomputable def ec53021_3611_1_714 :
    Nat :=
  Nat.add ec53021_3611_1_525 ec53021_3611_1_481

@[reducible] noncomputable def ec53021_3611_1_716 :
    Nat :=
  Nat.add ec53021_3611_1_590 ec53021_3611_1_445

@[reducible] noncomputable def ec53021_3611_1_717 :
    Nat :=
  ec53021_3611_1_3 ec53021_3611_1_714

@[reducible] noncomputable def ec53021_3611_1_720 :
    Nat :=
  Nat.add ec53021_3611_1_527 ec53021_3611_1_517

@[reducible] noncomputable def ec53021_3611_1_721 :
    Nat :=
  Nat.add ec53021_3611_1_543 ec53021_3611_1_511

@[reducible] noncomputable def ec53021_3611_1_727 :
    Nat :=
  ec53021_3611_1_18 ec53021_3611_1_721

@[reducible] noncomputable def ec53021_3611_1_728 :
    Nat :=
  ec53021_3611_1_3 ec53021_3611_1_720

@[reducible] noncomputable def ec53021_3611_1_733 :
    Nat :=
  Nat.add ec53021_3611_1_530 ec53021_3611_1_573

@[reducible] noncomputable def ec53021_3611_1_737 :
    Nat :=
  Nat.add ec53021_3611_1_397 ec53021_3611_1_660

theorem ec53021_3611_1_747 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53021_3611_1_53 ec53021_3611_1_404 ec53021_3611_1_26 ec53021_3611_1_183 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec53021_3611_1_53 ec53021_3611_1_404 ec53021_3611_1_26 ec53021_3611_1_292 ec53021_3611_1_183 ec53021_3611_1_458

@[reducible] noncomputable def ec53021_3611_1_767 :
    Nat :=
  Nat.add ec53021_3611_1_716 ec53021_3611_1_436

@[reducible] noncomputable def ec53021_3611_1_769 :
    Nat :=
  ec53021_3611_1_18 ec53021_3611_1_767

@[reducible] noncomputable def ec53021_3611_1_770 :
    Nat :=
  Nat.add ec53021_3611_1_403 ec53021_3611_1_733

@[reducible] noncomputable def ec53021_3611_1_774 :
    Nat :=
  ec53021_3611_1_3 ec53021_3611_1_770

theorem ec53021_3611_1_799 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec53021_3611_1_87 (ec53021_3611_1_506 P) ec53021_3611_1_64 (ec53021_3611_1_410 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_584 P ec53021_3611_1_64 (ec53021_3611_1_54 P) (ec53021_3611_1_410 P) (ec53021_3611_1_583 P)

@[reducible] noncomputable def ec53021_3611_1_813 :
    Nat :=
  Nat.add ec53021_3611_1_712 ec53021_3611_1_659

@[reducible] noncomputable def ec53021_3611_1_820 :
    Nat :=
  Nat.add ec53021_3611_1_693 ec53021_3611_1_686

@[reducible] noncomputable def ec53021_3611_1_827 :
    Nat :=
  Nat.add ec53021_3611_1_727 ec53021_3611_1_671

@[reducible] noncomputable def ec53021_3611_1_835 :
    Nat :=
  Nat.add ec53021_3611_1_687 ec53021_3611_1_737

@[reducible] noncomputable def ec53021_3611_1_836 :
    Nat :=
  Nat.add ec53021_3611_1_717 ec53021_3611_1_728

@[reducible] noncomputable def ec53021_3611_1_852 :
    Nat :=
  Nat.add ec53021_3611_1_774 ec53021_3611_1_680

theorem ec53021_3611_1_862 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec53021_3611_1_87 (ec53021_3611_1_506 P) ec53021_3611_1_28 ec53021_3611_1_195 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_584 P ec53021_3611_1_28 (ec53021_3611_1_299 P) ec53021_3611_1_195 (ec53021_3611_1_799 P)

theorem ec53021_3611_1_864 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec53021_3611_1_159 (ec53021_3611_1_665 P) ec53021_3611_1_90 ec53021_3611_1_512 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_697 P ec53021_3611_1_90 (ec53021_3611_1_299 P) ec53021_3611_1_512 (ec53021_3611_1_695 P)

@[reducible] noncomputable def ec53021_3611_1_876 :
    Nat :=
  Nat.add ec53021_3611_1_769 ec53021_3611_1_820

@[reducible] noncomputable def ec53021_3611_1_889 :
    Nat :=
  Nat.add ec53021_3611_1_836 ec53021_3611_1_813

theorem ec53021_3611_1_893 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec53021_3611_1_159 (ec53021_3611_1_665 P) ec53021_3611_1_57 ec53021_3611_1_311 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_697 P ec53021_3611_1_57 ec53021_3611_1_292 ec53021_3611_1_311 (ec53021_3611_1_864 P)

theorem ec53021_3611_1_896 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58643396) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58643396) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58643396) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_346 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r)

theorem ec53021_3611_1_897 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58643396) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58643396) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58643396) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_346 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r)

theorem ec53021_3611_1_898 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58643396) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58643396) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58643396) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r)

theorem ec53021_3611_1_899 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r) ec53021_3611_1_346 (ec53021_3611_1_891 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r)

theorem ec53021_3611_1_901 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_900 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_900 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_900 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_3611_1_900 P r)

theorem ec53021_3611_1_902 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_900 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_900 P r) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_3611_1_900 P r)

theorem ec53021_3611_1_903 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3611_1_900 P r)

@[reducible] noncomputable def ec53021_3611_1_904 :
    Nat :=
  Nat.add ec53021_3611_1_827 ec53021_3611_1_852

theorem ec53021_3611_1_905 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_900 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_900 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3611_1_900 P r)

theorem ec53021_3611_1_906 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3611_1_900 P r)

theorem ec53021_3611_1_907 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_900 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_900 P r) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_3611_1_900 P r)

theorem ec53021_3611_1_908 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_900 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_900 P r) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3611_1_900 P r)

theorem ec53021_3611_1_909 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_900 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_900 P r) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3611_1_900 P r)

theorem ec53021_3611_1_910 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_900 P r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_900 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3611_1_900 P r)

theorem ec53021_3611_1_917 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_900 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3611_1_292) ec53021_3611_1_413 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_900 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53021_3611_1_292)) (Nat.mul n ec53021_3611_1_413) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_905 P r ec53021_3611_1_292 ec53021_3611_1_413

theorem ec53021_3611_1_922 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec53021_3611_1_159 (ec53021_3611_1_665 P) ec53021_3611_1_7 ec53021_3611_1_170 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_697 P ec53021_3611_1_7 ec53021_3611_1_108 ec53021_3611_1_170 (ec53021_3611_1_893 P)

@[reducible] noncomputable def ec53021_3611_1_927 :
    Nat :=
  Nat.add ec53021_3611_1_835 ec53021_3611_1_889

theorem ec53021_3611_1_929 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec53021_3611_1_159 (ec53021_3611_1_665 P)) ec53021_3611_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_159 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_694 P (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec53021_3611_1_922 P)

@[reducible] noncomputable def ec53021_3611_1_955 :
    Nat :=
  Nat.add ec53021_3611_1_876 ec53021_3611_1_904

theorem ec53021_3611_1_968 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r)) ec53021_3611_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_346 ec53021_3611_1_331) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_897 P r ec53021_3611_1_331 ec53021_3611_1_43 (ec53021_3611_1_885 P r) (ec53021_3611_1_899 P r)

theorem ec53021_3611_1_969 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r) ec53021_3611_1_331 (ec53021_3611_1_885 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_898 P r ec53021_3611_1_331 ec53021_3611_1_43 (ec53021_3611_1_885 P r) (ec53021_3611_1_899 P r)

theorem ec53021_3611_1_985 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3611_1_978 P r C i)

theorem ec53021_3611_1_986 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53021_3611_1_978 P r C i)

theorem ec53021_3611_1_991 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_3611_1_978 P r C i)

theorem ec53021_3611_1_1003 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r) ec53021_3611_1_317 (ec53021_3611_1_878 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_898 P r ec53021_3611_1_317 (ec53021_3611_1_102 P) (ec53021_3611_1_878 P r) (ec53021_3611_1_969 P r)

theorem ec53021_3611_1_1005 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r) ec53021_3611_1_307 (ec53021_3611_1_870 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_898 P r ec53021_3611_1_307 (ec53021_3611_1_296 P) (ec53021_3611_1_870 P r) (ec53021_3611_1_1003 P r)

theorem ec53021_3611_1_1008 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r)) (ec53021_3611_1_54 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_346 ec53021_3611_1_294) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_897 P r ec53021_3611_1_294 (ec53021_3611_1_54 P) (ec53021_3611_1_863 P r) (ec53021_3611_1_1005 P r)

theorem ec53021_3611_1_1009 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r) ec53021_3611_1_294 (ec53021_3611_1_863 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_898 P r ec53021_3611_1_294 (ec53021_3611_1_54 P) (ec53021_3611_1_863 P r) (ec53021_3611_1_1005 P r)

theorem ec53021_3611_1_1012 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r) ec53021_3611_1_276 (ec53021_3611_1_850 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_898 P r ec53021_3611_1_276 (ec53021_3611_1_46 P r) (ec53021_3611_1_850 P) (ec53021_3611_1_1009 P r)

theorem ec53021_3611_1_1014 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r) ec53021_3611_1_263 (ec53021_3611_1_831 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_898 P r ec53021_3611_1_263 (ec53021_3611_1_299 P) (ec53021_3611_1_831 P) (ec53021_3611_1_1012 P r)

theorem ec53021_3611_1_1015 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r) ec53021_3611_1_252 (ec53021_3611_1_815 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_898 P r ec53021_3611_1_252 ec53021_3611_1_39 (ec53021_3611_1_815 P) (ec53021_3611_1_1014 P r)

theorem ec53021_3611_1_1017 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r) ec53021_3611_1_218 (ec53021_3611_1_790 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_898 P r ec53021_3611_1_218 ec53021_3611_1_42 (ec53021_3611_1_790 P) (ec53021_3611_1_1015 P r)

theorem ec53021_3611_1_1019 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r) ec53021_3611_1_202 (ec53021_3611_1_766 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_898 P r ec53021_3611_1_202 ec53021_3611_1_37 (ec53021_3611_1_766 P) (ec53021_3611_1_1017 P r)

theorem ec53021_3611_1_1022 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r) ec53021_3611_1_134 (ec53021_3611_1_732 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_898 P r ec53021_3611_1_134 ec53021_3611_1_292 (ec53021_3611_1_732 P) (ec53021_3611_1_1019 P r)

theorem ec53021_3611_1_1023 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3611_1_292) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_346 ec53021_3611_1_134) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_896 P r ec53021_3611_1_134 ec53021_3611_1_292 (ec53021_3611_1_732 P) (ec53021_3611_1_1019 P r)

theorem ec53021_3611_1_1024 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r) ec53021_3611_1_86 (ec53021_3611_1_534 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_898 P r ec53021_3611_1_86 (ec53021_3611_1_489 P) (ec53021_3611_1_534 P) (ec53021_3611_1_1022 P r)

theorem ec53021_3611_1_1026 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r) ec53021_3611_1_61 ec53021_3611_1_450 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_898 P r ec53021_3611_1_61 (ec53021_3611_1_35 P) ec53021_3611_1_450 (ec53021_3611_1_1024 P r)

theorem ec53021_3611_1_1027 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r) ec53021_3611_1_12 ec53021_3611_1_167 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_898 P r ec53021_3611_1_12 ec53021_3611_1_334 ec53021_3611_1_167 (ec53021_3611_1_1026 P r)

theorem ec53021_3611_1_1037 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3611_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add (nat_lit 0) ec53021_3611_1_358) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_909 P r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3611_1_69 (nat_lit 0) ec53021_3611_1_358 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_3611_1_900 P r)) (ec53021_3611_1_897 P r (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 58643396)) (ec53021_3611_1_1027 P r))

theorem ec53021_3611_1_1038 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add (nat_lit 0) ec53021_3611_1_358) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1037 P r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec53021_3611_1_1039 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_900 P r) ec53021_3611_1_309 ec53021_3611_1_427 → @LT.lt.{0} Real Real.instLT ec53021_3611_1_119 ec53021_3611_1_309 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_382 ec53021_3611_1_427) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_909 P r ec53021_3611_1_119 ec53021_3611_1_309 ec53021_3611_1_382 ec53021_3611_1_427 (ec53021_3611_1_905 P r ec53021_3611_1_69 ec53021_3611_1_360 (nat_lit 69) (ec53021_3611_1_896 P r (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 58643396)) (ec53021_3611_1_1027 P r)))

theorem ec53021_3611_1_1041 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) ec53021_3611_1_659 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_712 ec53021_3611_1_659) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_906 P r ec53021_3611_1_712 ec53021_3611_1_659 Bool.false Bool.false (ec53021_3611_1_903 P r ec53021_3611_1_708 Bool.false (nat_lit 1647999) (ec53021_3611_1_908 P r ec53021_3611_1_292 ec53021_3611_1_43 ec53021_3611_1_413 ec53021_3611_1_573 (ec53021_3611_1_1023 P r) (ec53021_3611_1_968 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))

theorem ec53021_3611_1_1043 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.mul (Nat.succ (nat_lit 3789548)) ec53021_3611_1_379) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_903 P r ec53021_3611_1_379 Bool.true (nat_lit 3789548) (ec53021_3611_1_1038 P r)

theorem ec53021_3611_1_1051 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) ec53021_3611_1_660 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_397 ec53021_3611_1_660) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_906 P r ec53021_3611_1_397 ec53021_3611_1_660 Bool.true Bool.true (ec53021_3611_1_1043 P r)

theorem ec53021_3611_1_1053 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE ec53021_3611_1_334 (ec53021_3611_1_102 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_378 ec53021_3611_1_551) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_907 P r ec53021_3611_1_334 (ec53021_3611_1_102 P) ec53021_3611_1_378 ec53021_3611_1_551 (ec53021_3611_1_896 P r ec53021_3611_1_12 ec53021_3611_1_334 ec53021_3611_1_167 (ec53021_3611_1_1026 P r)) (ec53021_3611_1_897 P r ec53021_3611_1_317 (ec53021_3611_1_102 P) (ec53021_3611_1_878 P r) (ec53021_3611_1_969 P r))

theorem ec53021_3611_1_1066 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (ec53021_3611_1_46 P r) (ec53021_3611_1_489 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_505 ec53021_3611_1_407) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_907 P r (ec53021_3611_1_46 P r) (ec53021_3611_1_489 P) ec53021_3611_1_505 ec53021_3611_1_407 (ec53021_3611_1_896 P r ec53021_3611_1_276 (ec53021_3611_1_46 P r) (ec53021_3611_1_850 P) (ec53021_3611_1_1009 P r)) (ec53021_3611_1_897 P r ec53021_3611_1_86 (ec53021_3611_1_489 P) (ec53021_3611_1_534 P) (ec53021_3611_1_1022 P r))

theorem ec53021_3611_1_1067 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_3611_1_42 ec53021_3611_1_72 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_482 ec53021_3611_1_449) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_908 P r ec53021_3611_1_72 ec53021_3611_1_42 ec53021_3611_1_482 ec53021_3611_1_449 (ec53021_3611_1_905 P r ec53021_3611_1_39 ec53021_3611_1_466 (nat_lit 6) (ec53021_3611_1_896 P r ec53021_3611_1_252 ec53021_3611_1_39 (ec53021_3611_1_815 P) (ec53021_3611_1_1014 P r))) (ec53021_3611_1_897 P r ec53021_3611_1_218 ec53021_3611_1_42 (ec53021_3611_1_790 P) (ec53021_3611_1_1015 P r))

theorem ec53021_3611_1_1069 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_482 ec53021_3611_1_449) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1067 P r ec53021_3611_1_109

theorem ec53021_3611_1_1075 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_3611_1_489 P) (ec53021_3611_1_328 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_403 ec53021_3611_1_733) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_902 P r (ec53021_3611_1_489 P) (ec53021_3611_1_328 P) ec53021_3611_1_403 ec53021_3611_1_733 (ec53021_3611_1_896 P r ec53021_3611_1_86 (ec53021_3611_1_489 P) (ec53021_3611_1_534 P) (ec53021_3611_1_1022 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_3611_1_900 P r) (ec53021_3611_1_296 P) ec53021_3611_1_43 ec53021_3611_1_530 ec53021_3611_1_573 (ec53021_3611_1_897 P r ec53021_3611_1_307 (ec53021_3611_1_296 P) (ec53021_3611_1_870 P r) (ec53021_3611_1_1003 P r)) (ec53021_3611_1_968 P r))

theorem ec53021_3611_1_1076 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.mul (Nat.succ (nat_lit 275199)) ec53021_3611_1_684) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_903 P r ec53021_3611_1_684 Bool.false (nat_lit 275199) (ec53021_3611_1_1069 P r)

theorem ec53021_3611_1_1085 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (ec53021_3611_1_299 P) (ec53021_3611_1_35 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_478 ec53021_3611_1_392) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_907 P r (ec53021_3611_1_299 P) (ec53021_3611_1_35 P) ec53021_3611_1_478 ec53021_3611_1_392 (ec53021_3611_1_896 P r ec53021_3611_1_263 (ec53021_3611_1_299 P) (ec53021_3611_1_831 P) (ec53021_3611_1_1012 P r)) (ec53021_3611_1_897 P r ec53021_3611_1_61 (ec53021_3611_1_35 P) ec53021_3611_1_450 (ec53021_3611_1_1024 P r))

theorem ec53021_3611_1_1086 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) ec53021_3611_1_686 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_693 ec53021_3611_1_686) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_906 P r ec53021_3611_1_693 ec53021_3611_1_686 Bool.false Bool.false (ec53021_3611_1_1076 P r)

theorem ec53021_3611_1_1092 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE ec53021_3611_1_301 ec53021_3611_1_78 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_431 ec53021_3611_1_483) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_907 P r ec53021_3611_1_301 ec53021_3611_1_78 ec53021_3611_1_431 ec53021_3611_1_483 (ec53021_3611_1_917 P r (nat_lit 594) (ec53021_3611_1_1023 P r)) (ec53021_3611_1_910 P r ec53021_3611_1_39 ec53021_3611_1_467 (nat_lit 256) (ec53021_3611_1_897 P r ec53021_3611_1_252 ec53021_3611_1_39 (ec53021_3611_1_815 P) (ec53021_3611_1_1014 P r)))

theorem ec53021_3611_1_1093 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_431 ec53021_3611_1_483) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1092 P r ec53021_3611_1_208

theorem ec53021_3611_1_1101 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.mul (Nat.succ (nat_lit 6449)) ec53021_3611_1_679) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_903 P r ec53021_3611_1_679 Bool.false (nat_lit 6449) (ec53021_3611_1_1093 P r)

theorem ec53021_3611_1_1108 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) ec53021_3611_1_737 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_687 ec53021_3611_1_737) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_906 P r ec53021_3611_1_687 ec53021_3611_1_737 Bool.false Bool.true (ec53021_3611_1_1101 P r)

theorem ec53021_3611_1_1110 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_3611_1_37 ec53021_3611_1_180 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_716 ec53021_3611_1_436) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_908 P r ec53021_3611_1_180 ec53021_3611_1_37 ec53021_3611_1_716 ec53021_3611_1_436 (ec53021_3611_1_901 P r ec53021_3611_1_82 ec53021_3611_1_42 ec53021_3611_1_590 ec53021_3611_1_445 (ec53021_3611_1_905 P r ec53021_3611_1_43 ec53021_3611_1_563 (nat_lit 6) (ec53021_3611_1_896 P r ec53021_3611_1_331 ec53021_3611_1_43 (ec53021_3611_1_885 P r) (ec53021_3611_1_899 P r))) (ec53021_3611_1_896 P r ec53021_3611_1_218 ec53021_3611_1_42 (ec53021_3611_1_790 P) (ec53021_3611_1_1015 P r))) (ec53021_3611_1_897 P r ec53021_3611_1_202 ec53021_3611_1_37 (ec53021_3611_1_766 P) (ec53021_3611_1_1017 P r))

theorem ec53021_3611_1_1111 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_716 ec53021_3611_1_436) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1110 P r ec53021_3611_1_207

theorem ec53021_3611_1_1114 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_3611_1_334 ec53021_3611_1_37 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_430 ec53021_3611_1_377) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_908 P r ec53021_3611_1_37 ec53021_3611_1_334 ec53021_3611_1_430 ec53021_3611_1_377 (ec53021_3611_1_896 P r ec53021_3611_1_202 ec53021_3611_1_37 (ec53021_3611_1_766 P) (ec53021_3611_1_1017 P r)) (ec53021_3611_1_897 P r ec53021_3611_1_12 ec53021_3611_1_334 ec53021_3611_1_167 (ec53021_3611_1_1026 P r))

theorem ec53021_3611_1_1121 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_430 ec53021_3611_1_377) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1114 P r ec53021_3611_1_528

theorem ec53021_3611_1_1125 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.mul (Nat.succ (nat_lit 275199)) ec53021_3611_1_767) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_903 P r ec53021_3611_1_767 Bool.false (nat_lit 275199) (ec53021_3611_1_1111 P r)

theorem ec53021_3611_1_1131 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.mul (Nat.succ (nat_lit 275199)) ec53021_3611_1_655) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_903 P r ec53021_3611_1_655 Bool.false (nat_lit 275199) (ec53021_3611_1_1121 P r)

theorem ec53021_3611_1_1132 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_900 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_35 P) ec53021_3611_1_308)) (Nat.add ec53021_3611_1_393 ec53021_3611_1_425) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_901 P r (ec53021_3611_1_35 P) ec53021_3611_1_308 ec53021_3611_1_393 ec53021_3611_1_425 (ec53021_3611_1_896 P r ec53021_3611_1_61 (ec53021_3611_1_35 P) ec53021_3611_1_450 (ec53021_3611_1_1024 P r)) (ec53021_3611_1_917 P r (nat_lit 4) (ec53021_3611_1_1023 P r))

theorem ec53021_3611_1_1139 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) ec53021_3611_1_820 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_769 ec53021_3611_1_820) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_906 P r ec53021_3611_1_769 ec53021_3611_1_820 Bool.false Bool.false (ec53021_3611_1_1125 P r)

theorem ec53021_3611_1_1146 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT ec53021_3611_1_119 ec53021_3611_1_309 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_382 ec53021_3611_1_427) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1039 P r (ec53021_3611_1_910 P r ec53021_3611_1_292 ec53021_3611_1_417 (nat_lit 100) (ec53021_3611_1_897 P r ec53021_3611_1_134 ec53021_3611_1_292 (ec53021_3611_1_732 P) (ec53021_3611_1_1019 P r)))

theorem ec53021_3611_1_1147 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_382 ec53021_3611_1_427) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1146 P r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec53021_3611_1_1156 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.mul (Nat.succ (nat_lit 54920)) ec53021_3611_1_653) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_903 P r ec53021_3611_1_653 Bool.true (nat_lit 54920) (ec53021_3611_1_1147 P r)

theorem ec53021_3611_1_1195 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 58643396) ec53021_3611_1_346 (Nat.add (Nat.add ec53021_3611_1_927 ec53021_3611_1_955) (Nat.mul (Nat.succ n) (Nat.add (Nat.add ec53021_3611_1_393 ec53021_3611_1_425) (ec53021_3611_1_356 ec53021_3611_1_276))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r)) (Nat.add ec53021_3611_1_927 ec53021_3611_1_955) Bool.true → @LT.lt.{0} Real Real.instLT (ec53021_3611_1_46 P r) (ec53021_3611_1_342 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r) (Nat.add ec53021_3611_1_927 ec53021_3611_1_955) (ec53021_3611_1_46 P r) (ec53021_3611_1_342 P) (ec53021_3611_1_356 ec53021_3611_1_276) (Nat.add ec53021_3611_1_393 ec53021_3611_1_425) (ec53021_3611_1_897 P r ec53021_3611_1_276 (ec53021_3611_1_46 P r) (ec53021_3611_1_850 P) (ec53021_3611_1_1009 P r)) (ec53021_3611_1_1132 P r)

theorem ec53021_3611_1_1196 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 58643396) ec53021_3611_1_346 (Nat.add (Nat.add ec53021_3611_1_927 ec53021_3611_1_955) (Nat.mul (Nat.succ (nat_lit 3199)) (Nat.add (Nat.add ec53021_3611_1_393 ec53021_3611_1_425) (ec53021_3611_1_356 ec53021_3611_1_276))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r)) (Nat.add ec53021_3611_1_927 ec53021_3611_1_955) Bool.true → @LT.lt.{0} Real Real.instLT (ec53021_3611_1_46 P r) (ec53021_3611_1_342 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1195 P r (nat_lit 3199)

theorem ec53021_3611_1_1197 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 58643396) ec53021_3611_1_346 (ec53021_3611_1_891 P r)) (Nat.add ec53021_3611_1_927 ec53021_3611_1_955) Bool.true → @LT.lt.{0} Real Real.instLT (ec53021_3611_1_46 P r) (ec53021_3611_1_342 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1196 P r (@Eq.refl.{1} Bool Bool.true)

theorem ec53021_3611_1_1219 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_712 ec53021_3611_1_659) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1041 P r (ec53021_3611_1_1131 P r)

theorem ec53021_3611_1_1245 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_397 ec53021_3611_1_660) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1051 P r (ec53021_3611_1_1156 P r)

theorem ec53021_3611_1_1318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_687 ec53021_3611_1_737) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1108 P r (ec53021_3611_1_1245 P r)

theorem ec53021_3611_1_1327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) ec53021_3611_1_889 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_900 P r) (Nat.add ec53021_3611_1_835 ec53021_3611_1_889) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_906 P r ec53021_3611_1_835 ec53021_3611_1_889 Bool.true Bool.false (ec53021_3611_1_1318 P r)

end Plan

/-! ## Assembling on common lists -/

/-! ## Invoking the construction at sufficiently large q -/

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


