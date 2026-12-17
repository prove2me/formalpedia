-- Prove2me | Definitions.hex_cf.hex_f9.Def_OAIQ844VE585
-- name    : OAIQ844VE585
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T07:58:44.430733+00:00
-- url     : https://prove2.me/theorems/cff9a09c-dd5d-5a1d-982c-21d1329ac288
-- title:
--   Definitions bundle OAIQ844VE585 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 667 declarations of OpenAI's Lean: 297 definitions and 370 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Expands`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_110`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_142`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_145`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_147`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_153`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_157`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_160`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_161`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_163`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_164`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_165`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_167` and 257 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_NetworkExistence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/NetworkExistence.lean), [`EffectiveVojta_Obstruction_TranslationPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TranslationPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE576`, `OAIQ844VE578`, `OAIQ844VE579` and `OAIQ844VE580` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE591` and `OAIQ844VE592`.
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
import Definitions.hex_98.hex_7a.Def_OAIQ844VE578
import Definitions.hex_09.hex_85.Def_OAIQ844VE579
import Definitions.hex_f2.hex_0e.Def_OAIQ844VE580

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TranslationPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

variable {C : Setup P} {L v : ℝ} {b : Pad C L} {e : ℕ}

@[reducible] noncomputable def ec86419_2359_1_682 :
    Nat :=
  ec86419_2359_1_569 ec86419_2359_1_134

theorem ec86419_2359_1_1439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec86419_2359_1_19 P) ec86419_2359_1_76) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec86419_2359_1_481 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec86419_2359_1_79 P) (ec86419_2359_1_19 P) (ec86419_2359_1_1437 P) (ec86419_2359_1_22 P))

theorem ec86419_2359_1_1440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_571 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec86419_2359_1_571 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec86419_2359_1_51 P) (ec86419_2359_1_1439 P)

theorem ec86419_2359_1_1450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_609 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec86419_2359_1_94 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec86419_2359_1_609 P) (ec86419_2359_1_94 P) Bool.false (nat_lit 1) (nat_lit 2) (ec86419_2359_1_765 P) (@Eq.refl.{1} Bool Bool.true)).2 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8) ec86419_2359_1_77 (ec86419_2359_1_522 P) ec86419_2359_1_713 (ec86419_2359_1_94 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_2359_1_159 (nat_lit 0) (ec86419_2359_1_1176 P) (ec86419_2359_1_643 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec86419_2359_1_946 P Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_634 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (nat_lit 0) ec86419_2359_1_232 (ec86419_2359_1_643 P) (ec86419_2359_1_1044 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec86419_2359_1_571 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec86419_2359_1_1439 P) (ec86419_2359_1_51 P))) (ec86419_2359_1_1299 P)))

theorem ec86419_2359_1_1467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P)) (ec86419_2359_1_86 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_679 ec86419_2359_1_472) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1366 P ec86419_2359_1_472 (ec86419_2359_1_86 P) (ec86419_2359_1_1254 P) (ec86419_2359_1_1466 P)

theorem ec86419_2359_1_1473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 464) ec86419_2359_1_558 (ec86419_2359_1_1391 P v)) (ec86419_2359_1_12 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec86419_2359_1_558 ec86419_2359_1_134) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1394 P v ec86419_2359_1_134 (ec86419_2359_1_12 P v) (ec86419_2359_1_1297 P v) (ec86419_2359_1_1469 P v)

theorem ec86419_2359_1_1481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec86419_2359_1_577) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec86419_2359_1_679 ec86419_2359_1_89) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1367 P ec86419_2359_1_89 ec86419_2359_1_577 (ec86419_2359_1_843 P) (ec86419_2359_1_1478 P)

theorem ec86419_2359_1_1484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P) ec86419_2359_1_7 ec86419_2359_1_351 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1369 P ec86419_2359_1_7 (ec86419_2359_1_669 P) ec86419_2359_1_351 (ec86419_2359_1_1480 P)

theorem ec86419_2359_1_1494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1127 P) (Nat.add ec86419_2359_1_760 ec86419_2359_1_933) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1131 P ec86419_2359_1_760 ec86419_2359_1_933 Bool.true Bool.false (ec86419_2359_1_1142 P ec86419_2359_1_738 Bool.true (nat_lit 63) (ec86419_2359_1_1133 P ec86419_2359_1_289 ec86419_2359_1_125 ec86419_2359_1_433 ec86419_2359_1_530 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec86419_2359_1_1127 P) ec86419_2359_1_186 ec86419_2359_1_433 (ec86419_2359_1_1183 P (nat_lit 7) (ec86419_2359_1_1417 P))) (ec86419_2359_1_1139 P ec86419_2359_1_60 ec86419_2359_1_496 (nat_lit 10) (ec86419_2359_1_1128 P ec86419_2359_1_91 ec86419_2359_1_60 (ec86419_2359_1_621 P) (ec86419_2359_1_1318 P))) (ec86419_2359_1_237 ec86419_2359_1_735 (Nat.add ec86419_2359_1_693 ec86419_2359_1_708) ec86419_2359_1_289 ec86419_2359_1_125 ec86419_2359_1_350 ec86419_2359_1_455 (ec86419_2359_1_831 ec86419_2359_1_114 ec86419_2359_1_291 (nat_lit 7) (ec86419_2359_1_822 (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec86419_2359_1_1264)) (ec86419_2359_1_831 ec86419_2359_1_60 ec86419_2359_1_384 (nat_lit 10) (ec86419_2359_1_822 ec86419_2359_1_45 ec86419_2359_1_60 ec86419_2359_1_344 ec86419_2359_1_1219)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec86419_2359_1_819 ec86419_2359_1_693 ec86419_2359_1_708 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec86419_2359_1_819 ec86419_2359_1_109 ec86419_2359_1_186 ec86419_2359_1_490 ec86419_2359_1_394 (ec86419_2359_1_831 ec86419_2359_1_53 ec86419_2359_1_471 (nat_lit 10) (ec86419_2359_1_822 ec86419_2359_1_81 ec86419_2359_1_53 ec86419_2359_1_566 ec86419_2359_1_824)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec86419_2359_1_819 ec86419_2359_1_114 ec86419_2359_1_292 (nat_lit 7) (ec86419_2359_1_818 (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec86419_2359_1_1264)) (ec86419_2359_1_237 ec86419_2359_1_913 (Nat.add ec86419_2359_1_665 ec86419_2359_1_704) ec86419_2359_1_109 ec86419_2359_1_186 (Nat.mul (nat_lit 10) ec86419_2359_1_460) ec86419_2359_1_350 (ec86419_2359_1_1000 ec86419_2359_1_53 ec86419_2359_1_460 (nat_lit 10) (ec86419_2359_1_988 ec86419_2359_1_81 ec86419_2359_1_53 ec86419_2359_1_797 ec86419_2359_1_975)) (ec86419_2359_1_1001 ec86419_2359_1_114 ec86419_2359_1_291 (nat_lit 7) (ec86419_2359_1_974 (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec86419_2359_1_1332)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec86419_2359_1_983 ec86419_2359_1_665 ec86419_2359_1_704 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec86419_2359_1_983 ec86419_2359_1_610 ec86419_2359_1_186 ec86419_2359_1_455 ec86419_2359_1_394 (ec86419_2359_1_1001 ec86419_2359_1_577 ec86419_2359_1_384 (nat_lit 10) (ec86419_2359_1_974 ec86419_2359_1_45 ec86419_2359_1_577 ec86419_2359_1_344 ec86419_2359_1_1256)) (ec86419_2359_1_1000 ec86419_2359_1_114 ec86419_2359_1_292 (nat_lit 7) (ec86419_2359_1_988 (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec86419_2359_1_1332)) ec86419_2359_1_1431) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec86419_2359_1_983 ec86419_2359_1_651 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec86419_2359_1_983 ec86419_2359_1_53 ec86419_2359_1_577 ec86419_2359_1_471 ec86419_2359_1_327 (ec86419_2359_1_974 ec86419_2359_1_81 ec86419_2359_1_53 ec86419_2359_1_797 ec86419_2359_1_975) (ec86419_2359_1_988 ec86419_2359_1_45 ec86419_2359_1_577 ec86419_2359_1_344 ec86419_2359_1_1256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec86419_2359_1_819 ec86419_2359_1_670 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec86419_2359_1_819 ec86419_2359_1_71 ec86419_2359_1_60 ec86419_2359_1_460 ec86419_2359_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec86419_2359_1_819 ec86419_2359_1_53 ec86419_2359_1_460 (ec86419_2359_1_818 ec86419_2359_1_81 ec86419_2359_1_53 ec86419_2359_1_566 ec86419_2359_1_824)) (ec86419_2359_1_818 ec86419_2359_1_45 ec86419_2359_1_60 ec86419_2359_1_344 ec86419_2359_1_1219) ec86419_2359_1_38)))))) (ec86419_2359_1_1142 P ec86419_2359_1_906 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec86419_2359_1_1127 P) (ec86419_2359_1_419 P) (ec86419_2359_1_640 P) ec86419_2359_1_722 ec86419_2359_1_523 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec86419_2359_1_1127 P) (ec86419_2359_1_135 P) ec86419_2359_1_60 ec86419_2359_1_477 ec86419_2359_1_495 (ec86419_2359_1_1122 P ec86419_2359_1_5 (ec86419_2359_1_135 P) ec86419_2359_1_369 (ec86419_2359_1_1353 P)) (ec86419_2359_1_1122 P ec86419_2359_1_91 ec86419_2359_1_60 (ec86419_2359_1_621 P) (ec86419_2359_1_1318 P))) (ec86419_2359_1_1128 P ec86419_2359_1_168 (ec86419_2359_1_640 P) (ec86419_2359_1_761 P) (ec86419_2359_1_1118 P)) (ec86419_2359_1_1450 P)))

theorem ec86419_2359_1_1499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), @Eq.{1} Real (ec86419_2359_1_945 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_605 P) (ec86419_2359_1_605 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add ec86419_2359_1_737 ec86419_2359_1_1079) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1397 P v (ec86419_2359_1_945 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_605 P) (ec86419_2359_1_605 P)) ec86419_2359_1_737 ec86419_2359_1_1079 (ec86419_2359_1_1393 P v ec86419_2359_1_411 (ec86419_2359_1_945 P) (ec86419_2359_1_1347 P v) (ec86419_2359_1_1459 P v)) (ec86419_2359_1_1400 P v (ec86419_2359_1_605 P) (ec86419_2359_1_605 P) ec86419_2359_1_778 ec86419_2359_1_778 (ec86419_2359_1_1454 P v) (ec86419_2359_1_1454 P v))

theorem ec86419_2359_1_1500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add ec86419_2359_1_737 ec86419_2359_1_1079) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1499 P v (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec86419_2359_1_605 P) (ec86419_2359_1_605 P))

theorem ec86419_2359_1_1506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec86419_2359_1_692 ec86419_2359_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_859 ec86419_2359_1_784) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1375 P ec86419_2359_1_58 ec86419_2359_1_692 ec86419_2359_1_859 ec86419_2359_1_784 (ec86419_2359_1_1367 P ec86419_2359_1_510 ec86419_2359_1_58 (ec86419_2359_1_1273 P) (ec86419_2359_1_1462 P)) (ec86419_2359_1_1366 P ec86419_2359_1_264 ec86419_2359_1_692 (ec86419_2359_1_1198 P) (ec86419_2359_1_1471 P))

theorem ec86419_2359_1_1507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec86419_2359_1_608 ec86419_2359_1_105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_768 ec86419_2359_1_939) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1374 P ec86419_2359_1_608 ec86419_2359_1_105 ec86419_2359_1_768 ec86419_2359_1_939 (ec86419_2359_1_1371 P ec86419_2359_1_577 ec86419_2359_1_757 (nat_lit 594) (ec86419_2359_1_1481 P)) (ec86419_2359_1_1377 P ec86419_2359_1_52 ec86419_2359_1_927 (nat_lit 256) (ec86419_2359_1_1366 P ec86419_2359_1_580 ec86419_2359_1_52 (ec86419_2359_1_1328 P) (ec86419_2359_1_1448 P)))

theorem ec86419_2359_1_1508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec86419_2359_1_167 P) (ec86419_2359_1_86 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_808 ec86419_2359_1_840) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1374 P (ec86419_2359_1_167 P) (ec86419_2359_1_86 P) ec86419_2359_1_808 ec86419_2359_1_840 (ec86419_2359_1_1367 P ec86419_2359_1_326 (ec86419_2359_1_167 P) (ec86419_2359_1_1241 P) (ec86419_2359_1_1468 P)) (ec86419_2359_1_1467 P)

theorem ec86419_2359_1_1509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_768 ec86419_2359_1_939) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1507 P ec86419_2359_1_423

theorem ec86419_2359_1_1510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_859 ec86419_2359_1_784) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1506 P ec86419_2359_1_951

theorem ec86419_2359_1_1512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.mul (Nat.succ (nat_lit 7)) ec86419_2359_1_1206) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1401 P v ec86419_2359_1_1206 Bool.false (nat_lit 7) (ec86419_2359_1_1500 P v)

theorem ec86419_2359_1_1516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec86419_2359_1_53 ec86419_2359_1_577 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_757 ec86419_2359_1_876) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1375 P ec86419_2359_1_577 ec86419_2359_1_53 ec86419_2359_1_757 ec86419_2359_1_876 (ec86419_2359_1_1481 P) (ec86419_2359_1_1366 P ec86419_2359_1_531 ec86419_2359_1_53 (ec86419_2359_1_1295 P) (ec86419_2359_1_1457 P))

theorem ec86419_2359_1_1517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_757 ec86419_2359_1_876) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1516 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec86419_2359_1_1519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.mul (Nat.succ (nat_lit 749)) ec86419_2359_1_1165) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1372 P ec86419_2359_1_1165 Bool.false (nat_lit 749) (ec86419_2359_1_1509 P)

theorem ec86419_2359_1_1520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.mul (Nat.succ (nat_lit 31999)) ec86419_2359_1_1148) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1372 P ec86419_2359_1_1148 Bool.false (nat_lit 31999) (ec86419_2359_1_1510 P)

theorem ec86419_2359_1_1521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.mul (Nat.succ (nat_lit 191999)) ec86419_2359_1_1117) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1372 P ec86419_2359_1_1117 Bool.false (nat_lit 191999) (ec86419_2359_1_1517 P)

theorem ec86419_2359_1_1531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1395 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_945 P) (ec86419_2359_1_694 P v)) (Nat.add ec86419_2359_1_746 ec86419_2359_1_601) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1400 P v (ec86419_2359_1_945 P) (ec86419_2359_1_694 P v) ec86419_2359_1_746 ec86419_2359_1_601 (ec86419_2359_1_1463 P v) (ec86419_2359_1_1394 P v ec86419_2359_1_10 (ec86419_2359_1_694 P v) (ec86419_2359_1_1250 P v) (ec86419_2359_1_1477 P v))

theorem ec86419_2359_1_1532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) ec86419_2359_1_1209 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_1169 ec86419_2359_1_1209) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1378 P ec86419_2359_1_1169 ec86419_2359_1_1209 Bool.false Bool.true (ec86419_2359_1_1519 P)

theorem ec86419_2359_1_1533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec86419_2359_1_692 (ec86419_2359_1_167 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_787 ec86419_2359_1_804) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1374 P ec86419_2359_1_692 (ec86419_2359_1_167 P) ec86419_2359_1_787 ec86419_2359_1_804 (ec86419_2359_1_1367 P ec86419_2359_1_264 ec86419_2359_1_692 (ec86419_2359_1_1198 P) (ec86419_2359_1_1471 P)) (ec86419_2359_1_1366 P ec86419_2359_1_326 (ec86419_2359_1_167 P) (ec86419_2359_1_1241 P) (ec86419_2359_1_1468 P))

theorem ec86419_2359_1_1534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) ec86419_2359_1_1245 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_1157 ec86419_2359_1_1245) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1378 P ec86419_2359_1_1157 ec86419_2359_1_1245 Bool.false Bool.false (ec86419_2359_1_1520 P)

theorem ec86419_2359_1_1535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_808 ec86419_2359_1_840) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1508 P (ec86419_2359_1_1438 P)

theorem ec86419_2359_1_1538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) ec86419_2359_1_1204 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_1155 ec86419_2359_1_1204) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1378 P ec86419_2359_1_1155 ec86419_2359_1_1204 Bool.false Bool.false (ec86419_2359_1_1521 P)

theorem ec86419_2359_1_1539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec86419_2359_1_595 P) (ec86419_2359_1_174 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_772 ec86419_2359_1_853) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1373 P (ec86419_2359_1_595 P) (ec86419_2359_1_174 P) ec86419_2359_1_772 ec86419_2359_1_853 (ec86419_2359_1_1367 P ec86419_2359_1_176 (ec86419_2359_1_595 P) (ec86419_2359_1_1072 P) (ec86419_2359_1_1476 P)) (ec86419_2359_1_1377 P (ec86419_2359_1_86 P) ec86419_2359_1_840 (nat_lit 220) (ec86419_2359_1_1467 P))

theorem ec86419_2359_1_1540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_772 ec86419_2359_1_853) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1539 P (ec86419_2359_1_488 P)

theorem ec86419_2359_1_1546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec86419_2359_1_1395 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_526 P v) (ec86419_2359_1_12 P v)) (Nat.add ec86419_2359_1_652 ec86419_2359_1_695) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1400 P v (ec86419_2359_1_526 P v) (ec86419_2359_1_12 P v) ec86419_2359_1_652 ec86419_2359_1_695 (ec86419_2359_1_1394 P v ec86419_2359_1_95 (ec86419_2359_1_526 P v) (ec86419_2359_1_1275 P v) (ec86419_2359_1_1472 P v)) (ec86419_2359_1_1473 P v)

theorem ec86419_2359_1_1547 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.mul (Nat.succ (nat_lit 31999)) ec86419_2359_1_1147) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1372 P ec86419_2359_1_1147 Bool.false (nat_lit 31999) (ec86419_2359_1_1535 P)

theorem ec86419_2359_1_1550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec86419_2359_1_58 ec86419_2359_1_360 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_1175 ec86419_2359_1_854) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1375 P ec86419_2359_1_360 ec86419_2359_1_58 ec86419_2359_1_1175 ec86419_2359_1_854 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec86419_2359_1_1368 P) ec86419_2359_1_110 ec86419_2359_1_54 ec86419_2359_1_904 ec86419_2359_1_902 (ec86419_2359_1_1371 P ec86419_2359_1_53 ec86419_2359_1_880 (nat_lit 6) (ec86419_2359_1_1367 P ec86419_2359_1_531 ec86419_2359_1_53 (ec86419_2359_1_1295 P) (ec86419_2359_1_1457 P))) (ec86419_2359_1_1367 P ec86419_2359_1_552 ec86419_2359_1_54 (ec86419_2359_1_1317 P) (ec86419_2359_1_1456 P))) (ec86419_2359_1_1366 P ec86419_2359_1_510 ec86419_2359_1_58 (ec86419_2359_1_1273 P) (ec86419_2359_1_1462 P))

theorem ec86419_2359_1_1551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_1175 ec86419_2359_1_854) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1550 P ec86419_2359_1_416

theorem ec86419_2359_1_1553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.mul (Nat.succ (nat_lit 3199)) ec86419_2359_1_1129) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1372 P ec86419_2359_1_1129 Bool.false (nat_lit 3199) (ec86419_2359_1_1540 P)

theorem ec86419_2359_1_1555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_787 ec86419_2359_1_804) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1533 P (ec86419_2359_1_1436 P)

theorem ec86419_2359_1_1558 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.mul (Nat.succ (nat_lit 31999)) ec86419_2359_1_1244) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1372 P ec86419_2359_1_1244 Bool.false (nat_lit 31999) (ec86419_2359_1_1551 P)

theorem ec86419_2359_1_1562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) ec86419_2359_1_1320 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_1152 ec86419_2359_1_1320) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1378 P ec86419_2359_1_1152 ec86419_2359_1_1320 Bool.false Bool.false (ec86419_2359_1_1553 P)

theorem ec86419_2359_1_1565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.mul (Nat.succ (nat_lit 31999)) ec86419_2359_1_1115) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1372 P ec86419_2359_1_1115 Bool.false (nat_lit 31999) (ec86419_2359_1_1555 P)

theorem ec86419_2359_1_1568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) ec86419_2359_1_1158 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_1135 ec86419_2359_1_1158) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1378 P ec86419_2359_1_1135 ec86419_2359_1_1158 Bool.false Bool.false (ec86419_2359_1_1565 P)

theorem ec86419_2359_1_1590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_921 ec86419_2359_1_961) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1578 P (ec86419_2359_1_1438 P)

theorem ec86419_2359_1_1591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec86419_2359_1_194 ec86419_2359_1_602 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_741 ec86419_2359_1_770) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1376 P ec86419_2359_1_194 ec86419_2359_1_602 ec86419_2359_1_741 ec86419_2359_1_770 (ec86419_2359_1_1371 P ec86419_2359_1_114 ec86419_2359_1_718 (nat_lit 69) (ec86419_2359_1_1367 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9282044)) (ec86419_2359_1_1484 P))) (ec86419_2359_1_1387 P (nat_lit 100) (ec86419_2359_1_1482 P))

theorem ec86419_2359_1_1592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_741 ec86419_2359_1_770) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1591 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec86419_2359_1_1595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.mul (Nat.succ (nat_lit 31999)) ec86419_2359_1_1212) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1409 P ec86419_2359_1_1212 Bool.false (nat_lit 31999) (ec86419_2359_1_1590 P)

theorem ec86419_2359_1_1596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.mul (Nat.succ (nat_lit 6118)) ec86419_2359_1_1067) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1372 P ec86419_2359_1_1067 Bool.true (nat_lit 6118) (ec86419_2359_1_1592 P)

theorem ec86419_2359_1_1597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), @Eq.{1} Real (ec86419_2359_1_526 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_12 P v) (ec86419_2359_1_130 P v)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add ec86419_2359_1_667 ec86419_2359_1_1035) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1397 P v (ec86419_2359_1_526 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_12 P v) (ec86419_2359_1_130 P v)) ec86419_2359_1_667 ec86419_2359_1_1035 (ec86419_2359_1_1393 P v ec86419_2359_1_95 (ec86419_2359_1_526 P v) (ec86419_2359_1_1275 P v) (ec86419_2359_1_1472 P v)) (ec86419_2359_1_1400 P v (ec86419_2359_1_12 P v) (ec86419_2359_1_130 P v) ec86419_2359_1_695 ec86419_2359_1_756 (ec86419_2359_1_1473 P v) (ec86419_2359_1_1458 P v))

theorem ec86419_2359_1_1598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add ec86419_2359_1_667 ec86419_2359_1_1035) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1597 P v (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec86419_2359_1_12 P v) (ec86419_2359_1_130 P v))

theorem ec86419_2359_1_1601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec86419_2359_1_668 P)) (ec86419_2359_1_705 ec86419_2359_1_615) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9282044) ec86419_2359_1_679 (Nat.add (Nat.add ec86419_2359_1_1389 ec86419_2359_1_1425) (Nat.mul (Nat.succ n) (Nat.add (ec86419_2359_1_705 ec86419_2359_1_615) (Nat.add ec86419_2359_1_740 ec86419_2359_1_777))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P)) (Nat.add ec86419_2359_1_1389 ec86419_2359_1_1425) Bool.true → @LT.lt.{0} Real Real.instLT (ec86419_2359_1_926 P) (ec86419_2359_1_668 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P) (Nat.add ec86419_2359_1_1389 ec86419_2359_1_1425) (ec86419_2359_1_926 P) (ec86419_2359_1_668 P) (Nat.add ec86419_2359_1_740 ec86419_2359_1_777) (ec86419_2359_1_705 ec86419_2359_1_615) (ec86419_2359_1_1585 P)

theorem ec86419_2359_1_1602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.mul (Nat.succ (nat_lit 3)) ec86419_2359_1_1164) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1401 P v ec86419_2359_1_1164 Bool.false (nat_lit 3) (ec86419_2359_1_1598 P v)

theorem ec86419_2359_1_1606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), @Eq.{1} Real (ec86419_2359_1_1163 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_945 P) (ec86419_2359_1_694 P v)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add ec86419_2359_1_717 ec86419_2359_1_963) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1397 P v (ec86419_2359_1_1163 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_945 P) (ec86419_2359_1_694 P v)) ec86419_2359_1_717 ec86419_2359_1_963 (ec86419_2359_1_1393 P v ec86419_2359_1_299 (ec86419_2359_1_1163 P v) (ec86419_2359_1_1316 P v) (ec86419_2359_1_1464 P v)) (ec86419_2359_1_1531 P v)

theorem ec86419_2359_1_1609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add ec86419_2359_1_717 ec86419_2359_1_963) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1606 P v (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec86419_2359_1_945 P) (ec86419_2359_1_694 P v))

theorem ec86419_2359_1_1610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) ec86419_2359_1_1116 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add ec86419_2359_1_1171 ec86419_2359_1_1116) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1399 P v ec86419_2359_1_1171 ec86419_2359_1_1116 Bool.false Bool.true (ec86419_2359_1_1602 P v)

theorem ec86419_2359_1_1613 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_949 ec86419_2359_1_886) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1599 P (ec86419_2359_1_1440 P)

theorem ec86419_2359_1_1615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.mul (Nat.succ (nat_lit 3)) ec86419_2359_1_1160) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1401 P v ec86419_2359_1_1160 Bool.false (nat_lit 3) (ec86419_2359_1_1609 P v)

theorem ec86419_2359_1_1618 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.mul (Nat.succ (nat_lit 399)) ec86419_2359_1_1191) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1409 P ec86419_2359_1_1191 Bool.false (nat_lit 399) (ec86419_2359_1_1613 P)

theorem ec86419_2359_1_1619 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_909 ec86419_2359_1_924) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1605 P (ec86419_2359_1_1436 P)

theorem ec86419_2359_1_1620 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9282044) ec86419_2359_1_679 (Nat.add (Nat.add ec86419_2359_1_1389 ec86419_2359_1_1425) (Nat.mul (Nat.succ n) (Nat.add (ec86419_2359_1_705 ec86419_2359_1_615) (Nat.add ec86419_2359_1_740 ec86419_2359_1_777))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P)) (Nat.add ec86419_2359_1_1389 ec86419_2359_1_1425) Bool.true → @LT.lt.{0} Real Real.instLT (ec86419_2359_1_926 P) (ec86419_2359_1_668 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1601 P (ec86419_2359_1_1367 P ec86419_2359_1_615 (ec86419_2359_1_668 P) (ec86419_2359_1_1338 P) (ec86419_2359_1_1433 P))

theorem ec86419_2359_1_1621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9282044) ec86419_2359_1_679 (Nat.add (Nat.add ec86419_2359_1_1389 ec86419_2359_1_1425) (Nat.mul (Nat.succ (nat_lit 3199)) (Nat.add (ec86419_2359_1_705 ec86419_2359_1_615) (Nat.add ec86419_2359_1_740 ec86419_2359_1_777))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P)) (Nat.add ec86419_2359_1_1389 ec86419_2359_1_1425) Bool.true → @LT.lt.{0} Real Real.instLT (ec86419_2359_1_926 P) (ec86419_2359_1_668 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1620 P (nat_lit 3199)

theorem ec86419_2359_1_1622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9282044) ec86419_2359_1_679 (ec86419_2359_1_1360 P)) (Nat.add ec86419_2359_1_1389 ec86419_2359_1_1425) Bool.true → @LT.lt.{0} Real Real.instLT (ec86419_2359_1_926 P) (ec86419_2359_1_668 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1621 P (@Eq.refl.{1} Bool Bool.true)

theorem ec86419_2359_1_1623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) ec86419_2359_1_1213 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add ec86419_2359_1_1166 ec86419_2359_1_1213) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1399 P v ec86419_2359_1_1166 ec86419_2359_1_1213 Bool.false Bool.false (ec86419_2359_1_1615 P v)

theorem ec86419_2359_1_1626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_1155 ec86419_2359_1_1204) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1538 P (ec86419_2359_1_1372 P ec86419_2359_1_1192 Bool.false (nat_lit 31999) (ec86419_2359_1_1375 P ec86419_2359_1_121 ec86419_2359_1_54 ec86419_2359_1_936 ec86419_2359_1_901 (ec86419_2359_1_1371 P ec86419_2359_1_52 ec86419_2359_1_919 (nat_lit 6) (ec86419_2359_1_1367 P ec86419_2359_1_580 ec86419_2359_1_52 (ec86419_2359_1_1328 P) (ec86419_2359_1_1448 P))) (ec86419_2359_1_1366 P ec86419_2359_1_552 ec86419_2359_1_54 (ec86419_2359_1_1317 P) (ec86419_2359_1_1456 P)) ec86419_2359_1_195))

theorem ec86419_2359_1_1627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.mul (Nat.succ (nat_lit 31999)) ec86419_2359_1_1182) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1409 P ec86419_2359_1_1182 Bool.false (nat_lit 31999) (ec86419_2359_1_1619 P)

theorem ec86419_2359_1_1628 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) ec86419_2359_1_1253 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1201 ec86419_2359_1_1253) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1411 P ec86419_2359_1_1201 ec86419_2359_1_1253 Bool.false Bool.false (ec86419_2359_1_1618 P)

theorem ec86419_2359_1_1632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) ec86419_2359_1_1215 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1196 ec86419_2359_1_1215) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1411 P ec86419_2359_1_1196 ec86419_2359_1_1215 Bool.false Bool.false (ec86419_2359_1_1627 P)

theorem ec86419_2359_1_1633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) ec86419_2359_1_1259 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_1277 ec86419_2359_1_1259) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1378 P ec86419_2359_1_1277 ec86419_2359_1_1259 Bool.false Bool.false (ec86419_2359_1_1626 P)

theorem ec86419_2359_1_1634 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), @Eq.{1} Real (ec86419_2359_1_694 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_526 P v) (ec86419_2359_1_12 P v)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add ec86419_2359_1_613 ec86419_2359_1_944) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1397 P v (ec86419_2359_1_694 P v) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_526 P v) (ec86419_2359_1_12 P v)) ec86419_2359_1_613 ec86419_2359_1_944 (ec86419_2359_1_1393 P v ec86419_2359_1_10 (ec86419_2359_1_694 P v) (ec86419_2359_1_1250 P v) (ec86419_2359_1_1477 P v)) (ec86419_2359_1_1546 P v)

theorem ec86419_2359_1_1635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add ec86419_2359_1_613 ec86419_2359_1_944) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1634 P v (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec86419_2359_1_526 P v) (ec86419_2359_1_12 P v))

theorem ec86419_2359_1_1638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.mul (Nat.succ (nat_lit 3)) ec86419_2359_1_1112) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1401 P v ec86419_2359_1_1112 Bool.false (nat_lit 3) (ec86419_2359_1_1635 P v)

theorem ec86419_2359_1_1639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1017 P) (Nat.add ec86419_2359_1_354 ec86419_2359_1_498) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_1017 P) ec86419_2359_1_203 (ec86419_2359_1_161 P) ec86419_2359_1_354 ec86419_2359_1_498 (ec86419_2359_1_1028 P ec86419_2359_1_114 ec86419_2359_1_245 (nat_lit 3519) (ec86419_2359_1_1006 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec86419_2359_1_1337 P))) (ec86419_2359_1_1030 P (ec86419_2359_1_86 P) ec86419_2359_1_456 (nat_lit 256) (ec86419_2359_1_1024 P ec86419_2359_1_78 (ec86419_2359_1_86 P) (ec86419_2359_1_801 P) (ec86419_2359_1_1013 P))) (ec86419_2359_1_1636 P)

theorem ec86419_2359_1_1642 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1017 P) (Nat.mul (Nat.succ (nat_lit 299)) ec86419_2359_1_690) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1026 P ec86419_2359_1_690 Bool.true (nat_lit 299) (ec86419_2359_1_1639 P)

theorem ec86419_2359_1_1645 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1017 P) ec86419_2359_1_731 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1017 P) (Nat.add ec86419_2359_1_728 ec86419_2359_1_731) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_1017 P) ec86419_2359_1_728 ec86419_2359_1_731 Bool.true Bool.false (ec86419_2359_1_1642 P)

theorem ec86419_2359_1_1648 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) ec86419_2359_1_1265 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add ec86419_2359_1_1132 ec86419_2359_1_1265) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1399 P v ec86419_2359_1_1132 ec86419_2359_1_1265 Bool.false Bool.true (ec86419_2359_1_1638 P v)

theorem ec86419_2359_1_1649 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1017 P) (Nat.add ec86419_2359_1_728 ec86419_2359_1_731) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1645 P (ec86419_2359_1_1026 P ec86419_2359_1_697 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec86419_2359_1_1017 P) (ec86419_2359_1_138 P) (ec86419_2359_1_596 P) ec86419_2359_1_492 ec86419_2359_1_399 (ec86419_2359_1_1028 P (ec86419_2359_1_86 P) ec86419_2359_1_452 (nat_lit 300) (ec86419_2359_1_1006 P ec86419_2359_1_78 (ec86419_2359_1_86 P) (ec86419_2359_1_801 P) (ec86419_2359_1_1013 P))) (ec86419_2359_1_1024 P ec86419_2359_1_50 (ec86419_2359_1_596 P) ec86419_2359_1_388 (ec86419_2359_1_1260 P)) (ec86419_2359_1_487 P)))

theorem ec86419_2359_1_1659 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec86419_2359_1_217 (ec86419_2359_1_625 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4531024) ec86419_2359_1_152 (ec86419_2359_1_931 P) (Nat.add ec86419_2359_1_728 ec86419_2359_1_731) ec86419_2359_1_217 (ec86419_2359_1_625 P) (Nat.mul (nat_lit 263925) ec86419_2359_1_258) (Nat.mul (nat_lit 64) ec86419_2359_1_345) (ec86419_2359_1_1030 P ec86419_2359_1_114 ec86419_2359_1_258 (nat_lit 263925) (ec86419_2359_1_1024 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec86419_2359_1_1337 P))) (ec86419_2359_1_1028 P (ec86419_2359_1_596 P) ec86419_2359_1_345 (nat_lit 64) (ec86419_2359_1_1006 P ec86419_2359_1_50 (ec86419_2359_1_596 P) ec86419_2359_1_388 (ec86419_2359_1_1260 P))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) (ec86419_2359_1_1649 P)

theorem ec86419_2359_1_1662 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1003 P) (Nat.add ec86419_2359_1_362 ec86419_2359_1_443) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_1003 P) ec86419_2359_1_217 (ec86419_2359_1_625 P) ec86419_2359_1_362 ec86419_2359_1_443 (ec86419_2359_1_1016 P ec86419_2359_1_114 ec86419_2359_1_267 (nat_lit 263925) (ec86419_2359_1_994 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212)) (ec86419_2359_1_1333 P))) (ec86419_2359_1_1023 P (ec86419_2359_1_596 P) ec86419_2359_1_335 (nat_lit 64) (ec86419_2359_1_1002 P ec86419_2359_1_32 (ec86419_2359_1_596 P) ec86419_2359_1_332 (ec86419_2359_1_1258 P))) (ec86419_2359_1_1659 P)

theorem ec86419_2359_1_1668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1003 P) ec86419_2359_1_701 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1003 P) (Nat.add ec86419_2359_1_642 ec86419_2359_1_701) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_1003 P) ec86419_2359_1_642 ec86419_2359_1_701 Bool.true Bool.false (ec86419_2359_1_1662 P)

theorem ec86419_2359_1_1675 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1207 ec86419_2359_1_937) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1653 P (ec86419_2359_1_1450 P)

theorem ec86419_2359_1_1679 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_1157 ec86419_2359_1_1245) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1534 P (ec86419_2359_1_1558 P)

theorem ec86419_2359_1_1680 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.mul (Nat.succ (nat_lit 399)) ec86419_2359_1_1252) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1409 P ec86419_2359_1_1252 Bool.false (nat_lit 399) (ec86419_2359_1_1675 P)

theorem ec86419_2359_1_1684 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1003 P) (Nat.add ec86419_2359_1_642 ec86419_2359_1_701) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1668 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_2359_1_1003 P) ec86419_2359_1_664 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec86419_2359_1_1003 P) (ec86419_2359_1_596 P) (ec86419_2359_1_59 P) ec86419_2359_1_386 ec86419_2359_1_479 (ec86419_2359_1_994 P ec86419_2359_1_32 (ec86419_2359_1_596 P) ec86419_2359_1_332 (ec86419_2359_1_1258 P)) (ec86419_2359_1_1002 P ec86419_2359_1_88 (ec86419_2359_1_59 P) (ec86419_2359_1_803 P) (ec86419_2359_1_1005 P)) (ec86419_2359_1_1440 P)))

theorem ec86419_2359_1_1685 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_758 ec86419_2359_1_1078) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1378 P ec86419_2359_1_758 ec86419_2359_1_1078 Bool.true Bool.true (ec86419_2359_1_1372 P ec86419_2359_1_743 Bool.true (nat_lit 422210) (ec86419_2359_1_1376 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_2359_1_114 (nat_lit 0) ec86419_2359_1_715 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec86419_2359_1_1368 P)) (ec86419_2359_1_1366 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9282044)) (ec86419_2359_1_1484 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec86419_2359_1_1596 P)

theorem ec86419_2359_1_1691 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec86419_2359_1_217 (ec86419_2359_1_113 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_244 (ec86419_2359_1_928 P) (Nat.add ec86419_2359_1_642 ec86419_2359_1_701) ec86419_2359_1_217 (ec86419_2359_1_113 P) ec86419_2359_1_355 (Nat.mul (nat_lit 64) ec86419_2359_1_466) (ec86419_2359_1_1023 P ec86419_2359_1_114 ec86419_2359_1_294 (nat_lit 263925) (ec86419_2359_1_1002 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212)) (ec86419_2359_1_1333 P))) (ec86419_2359_1_1016 P (ec86419_2359_1_59 P) ec86419_2359_1_466 (nat_lit 64) (ec86419_2359_1_994 P ec86419_2359_1_88 (ec86419_2359_1_59 P) (ec86419_2359_1_803 P) (ec86419_2359_1_1005 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec86419_2359_1_1684 P)

theorem ec86419_2359_1_1692 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_1135 ec86419_2359_1_1158) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1568 P (ec86419_2359_1_1547 P)

theorem ec86419_2359_1_1693 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_851 P) (Nat.add ec86419_2359_1_362 ec86419_2359_1_513) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec86419_2359_1_851 P) ec86419_2359_1_217 (ec86419_2359_1_113 P) ec86419_2359_1_362 ec86419_2359_1_513 (ec86419_2359_1_865 P ec86419_2359_1_114 ec86419_2359_1_267 (nat_lit 263925) (ec86419_2359_1_848 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212)) (ec86419_2359_1_1274 P))) (ec86419_2359_1_864 P (ec86419_2359_1_59 P) ec86419_2359_1_479 (nat_lit 64) (ec86419_2359_1_855 P ec86419_2359_1_88 (ec86419_2359_1_59 P) (ec86419_2359_1_618 P) (ec86419_2359_1_852 P))) (ec86419_2359_1_1691 P)

theorem ec86419_2359_1_1694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_851 P) ec86419_2359_1_702 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_851 P) (Nat.add ec86419_2359_1_681 ec86419_2359_1_702) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_851 P) ec86419_2359_1_681 ec86419_2359_1_702 Bool.true Bool.false (ec86419_2359_1_1693 P)

theorem ec86419_2359_1_1703 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_851 P) (Nat.add ec86419_2359_1_681 ec86419_2359_1_702) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1694 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_2359_1_851 P) ec86419_2359_1_661 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec86419_2359_1_851 P) (ec86419_2359_1_59 P) (ec86419_2359_1_135 P) ec86419_2359_1_466 ec86419_2359_1_335 (ec86419_2359_1_848 P ec86419_2359_1_88 (ec86419_2359_1_59 P) (ec86419_2359_1_618 P) (ec86419_2359_1_852 P)) (ec86419_2359_1_855 P ec86419_2359_1_32 (ec86419_2359_1_135 P) ec86419_2359_1_332 (ec86419_2359_1_1225 P)) (ec86419_2359_1_55 P)))

theorem ec86419_2359_1_1706 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec86419_2359_1_217 (ec86419_2359_1_236 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_244 (ec86419_2359_1_766 P) (Nat.add ec86419_2359_1_681 ec86419_2359_1_702) ec86419_2359_1_217 (ec86419_2359_1_236 P) ec86419_2359_1_355 (Nat.mul (nat_lit 64) ec86419_2359_1_386) (ec86419_2359_1_864 P ec86419_2359_1_114 ec86419_2359_1_294 (nat_lit 263925) (ec86419_2359_1_855 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212)) (ec86419_2359_1_1274 P))) (ec86419_2359_1_865 P (ec86419_2359_1_135 P) ec86419_2359_1_386 (nat_lit 64) (ec86419_2359_1_848 P ec86419_2359_1_32 (ec86419_2359_1_135 P) ec86419_2359_1_332 (ec86419_2359_1_1225 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec86419_2359_1_1703 P)

theorem ec86419_2359_1_1711 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1127 P) (Nat.add ec86419_2359_1_476 ec86419_2359_1_497) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1133 P ec86419_2359_1_217 (ec86419_2359_1_236 P) ec86419_2359_1_476 ec86419_2359_1_497 (ec86419_2359_1_1140 P ec86419_2359_1_114 ec86419_2359_1_390 (nat_lit 263925) (ec86419_2359_1_1122 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10564680)) (ec86419_2359_1_1382 P))) (ec86419_2359_1_1139 P (ec86419_2359_1_135 P) ec86419_2359_1_461 (nat_lit 64) (ec86419_2359_1_1128 P ec86419_2359_1_5 (ec86419_2359_1_135 P) ec86419_2359_1_369 (ec86419_2359_1_1353 P))) (ec86419_2359_1_1706 P)

theorem ec86419_2359_1_1714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1127 P) (Nat.mul (Nat.succ (nat_lit 9)) ec86419_2359_1_721) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1142 P ec86419_2359_1_721 Bool.true (nat_lit 9) (ec86419_2359_1_1711 P)

theorem ec86419_2359_1_1715 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add ec86419_2359_1_1166 ec86419_2359_1_1213) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1623 P v (ec86419_2359_1_1512 P v)

theorem ec86419_2359_1_1718 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1127 P) ec86419_2359_1_1159 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1127 P) (Nat.add ec86419_2359_1_750 ec86419_2359_1_1159) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1131 P ec86419_2359_1_750 ec86419_2359_1_1159 Bool.true Bool.true (ec86419_2359_1_1714 P)

theorem ec86419_2359_1_1728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) ec86419_2359_1_1329 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add ec86419_2359_1_1292 ec86419_2359_1_1329) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1399 P v ec86419_2359_1_1292 ec86419_2359_1_1329 Bool.false Bool.true (ec86419_2359_1_1715 P v)

theorem ec86419_2359_1_1735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1196 ec86419_2359_1_1215) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1632 P (ec86419_2359_1_1595 P)

theorem ec86419_2359_1_1736 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) ec86419_2359_1_1335 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1298 ec86419_2359_1_1335) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1411 P ec86419_2359_1_1298 ec86419_2359_1_1335 Bool.false Bool.false (ec86419_2359_1_1735 P)

theorem ec86419_2359_1_1737 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_1169 ec86419_2359_1_1209) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1532 P (ec86419_2359_1_1685 P)

theorem ec86419_2359_1_1738 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_1152 ec86419_2359_1_1320) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1562 P (ec86419_2359_1_1679 P)

theorem ec86419_2359_1_1739 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) ec86419_2359_1_1340 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_1293 ec86419_2359_1_1340) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1378 P ec86419_2359_1_1293 ec86419_2359_1_1340 Bool.true Bool.false (ec86419_2359_1_1737 P)

theorem ec86419_2359_1_1740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) ec86419_2359_1_1357 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_1344 ec86419_2359_1_1357) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1378 P ec86419_2359_1_1344 ec86419_2359_1_1357 Bool.false Bool.false (ec86419_2359_1_1738 P)

theorem ec86419_2359_1_1741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1127 P) (Nat.add ec86419_2359_1_750 ec86419_2359_1_1159) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1718 P (ec86419_2359_1_1494 P)

theorem ec86419_2359_1_1743 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec86419_2359_1_222 (ec86419_2359_1_678 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10564680) ec86419_2359_1_229 (ec86419_2359_1_1070 P) (Nat.add ec86419_2359_1_750 ec86419_2359_1_1159) ec86419_2359_1_222 (ec86419_2359_1_678 P) (Nat.mul (nat_lit 1319401) ec86419_2359_1_387) (Nat.mul (nat_lit 320) ec86419_2359_1_542) (ec86419_2359_1_1183 P (nat_lit 1319401) (ec86419_2359_1_1417 P)) (ec86419_2359_1_1140 P (ec86419_2359_1_640 P) ec86419_2359_1_542 (nat_lit 320) (ec86419_2359_1_1122 P ec86419_2359_1_168 (ec86419_2359_1_640 P) (ec86419_2359_1_761 P) (ec86419_2359_1_1118 P))) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (ec86419_2359_1_1741 P)

theorem ec86419_2359_1_1744 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1136 P) (Nat.add ec86419_2359_1_385 ec86419_2359_1_507) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1150 P ec86419_2359_1_222 (ec86419_2359_1_678 P) ec86419_2359_1_385 ec86419_2359_1_507 (ec86419_2359_1_1146 P ec86419_2359_1_114 ec86419_2359_1_266 (nat_lit 1319401) (ec86419_2359_1_1143 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 345956943104)) (ec86419_2359_1_1356 P))) (ec86419_2359_1_1149 P (ec86419_2359_1_640 P) ec86419_2359_1_467 (nat_lit 320) (ec86419_2359_1_1138 P ec86419_2359_1_63 (ec86419_2359_1_640 P) (ec86419_2359_1_815 P) (ec86419_2359_1_1141 P))) (ec86419_2359_1_1743 P)

theorem ec86419_2359_1_1745 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1136 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec86419_2359_1_686) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1151 P ec86419_2359_1_686 Bool.true (nat_lit 65535) (ec86419_2359_1_1744 P)

theorem ec86419_2359_1_1746 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1136 P) ec86419_2359_1_845 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1136 P) (Nat.add ec86419_2359_1_726 ec86419_2359_1_845) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_1136 P) ec86419_2359_1_726 ec86419_2359_1_845 Bool.true Bool.true (ec86419_2359_1_1745 P)

theorem ec86419_2359_1_1748 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1201 ec86419_2359_1_1253) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1628 P (ec86419_2359_1_1680 P)

theorem ec86419_2359_1_1750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1136 P) (Nat.add ec86419_2359_1_726 ec86419_2359_1_845) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1746 P (ec86419_2359_1_1151 P ec86419_2359_1_805 Bool.true (nat_lit 319) (ec86419_2359_1_1150 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec86419_2359_1_640 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec86419_2359_1_629 P) ec86419_2359_1_178) ec86419_2359_1_500 ec86419_2359_1_611 (ec86419_2359_1_1146 P (ec86419_2359_1_640 P) ec86419_2359_1_454 (nat_lit 65536) (ec86419_2359_1_1143 P ec86419_2359_1_63 (ec86419_2359_1_640 P) (ec86419_2359_1_815 P) (ec86419_2359_1_1141 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec86419_2359_1_1136 P) (ec86419_2359_1_629 P) ec86419_2359_1_178 ec86419_2359_1_331 ec86419_2359_1_320 (ec86419_2359_1_1143 P ec86419_2359_1_1 (ec86419_2359_1_609 P) ec86419_2359_1_379 (ec86419_2359_1_1321 P)) (ec86419_2359_1_1177 P (nat_lit 1048576) (ec86419_2359_1_1383 P))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec86419_2359_1_609 P)).2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec86419_2359_1_66 (ec86419_2359_1_800 P) (Nat.add ec86419_2359_1_231 ec86419_2359_1_559) (ec86419_2359_1_609 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec86419_2359_1_107 ec86419_2359_1_27) (nat_lit 0) (ec86419_2359_1_885 P ec86419_2359_1_27 (ec86419_2359_1_609 P) (ec86419_2359_1_314 P) (ec86419_2359_1_881 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec86419_2359_1_878 P)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_878 P) ec86419_2359_1_231 ec86419_2359_1_559 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec86419_2359_1_878 P) (ec86419_2359_1_94 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_2359_1_164 (nat_lit 0) (ec86419_2359_1_875 P (nat_lit 1) (ec86419_2359_1_94 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec86419_2359_1_1231 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec86419_2359_1_878 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8) ec86419_2359_1_77 (ec86419_2359_1_522 P) ec86419_2359_1_713 (ec86419_2359_1_94 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_2359_1_159 (nat_lit 0) (ec86419_2359_1_1176 P) (ec86419_2359_1_643 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec86419_2359_1_946 P Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec86419_2359_1_634 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (nat_lit 0) ec86419_2359_1_232 (ec86419_2359_1_643 P) (ec86419_2359_1_1044 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec86419_2359_1_571 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec86419_2359_1_56 P ec86419_2359_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1 (ec86419_2359_1_51 P))) (ec86419_2359_1_1299 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec86419_2359_1_878 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec86419_2359_1_609 P)) (ec86419_2359_1_94 P) ec86419_2359_1_318 ec86419_2359_1_154 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec86419_2359_1_878 P) (ec86419_2359_1_609 P) ec86419_2359_1_287 (nat_lit 2) (ec86419_2359_1_875 P ec86419_2359_1_27 (ec86419_2359_1_609 P) (ec86419_2359_1_314 P) (ec86419_2359_1_881 P))) (ec86419_2359_1_885 P (nat_lit 1) (ec86419_2359_1_94 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec86419_2359_1_1231 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec86419_2359_1_609 P) (ec86419_2359_1_94 P) Bool.false (nat_lit 1) (nat_lit 1) (ec86419_2359_1_765 P))))))))

theorem ec86419_2359_1_1752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_1277 ec86419_2359_1_1259) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1633 P (ec86419_2359_1_1692 P)

theorem ec86419_2359_1_1753 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec86419_2359_1_662 P) ec86419_2359_1_302 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 345956943104) ec86419_2359_1_160 (ec86419_2359_1_1080 P) (Nat.add ec86419_2359_1_726 ec86419_2359_1_845) (ec86419_2359_1_662 P) ec86419_2359_1_302 (Nat.mul (nat_lit 5) ec86419_2359_1_406) ec86419_2359_1_366 (ec86419_2359_1_1149 P (ec86419_2359_1_609 P) ec86419_2359_1_406 (nat_lit 5) (ec86419_2359_1_1138 P ec86419_2359_1_1 (ec86419_2359_1_609 P) ec86419_2359_1_379 (ec86419_2359_1_1321 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec86419_2359_1_1136 P) ec86419_2359_1_224 ec86419_2359_1_366 (ec86419_2359_1_1177 P (nat_lit 1345823744) (ec86419_2359_1_1383 P))) (nat_lit 63) (@Eq.refl.{1} Bool Bool.true) (ec86419_2359_1_1750 P)

theorem ec86419_2359_1_1754 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_896 P) (Nat.add ec86419_2359_1_414 ec86419_2359_1_284) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_907 P (ec86419_2359_1_662 P) ec86419_2359_1_302 ec86419_2359_1_414 ec86419_2359_1_284 (ec86419_2359_1_905 P (ec86419_2359_1_609 P) ec86419_2359_1_239 (nat_lit 5) (ec86419_2359_1_890 P ec86419_2359_1_11 (ec86419_2359_1_609 P) ec86419_2359_1_410 (ec86419_2359_1_892 P))) (ec86419_2359_1_905 P ec86419_2359_1_114 ec86419_2359_1_175 (nat_lit 1345823744) (ec86419_2359_1_890 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5383294996)) (ec86419_2359_1_1235 P))) (ec86419_2359_1_1753 P)

theorem ec86419_2359_1_1755 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_896 P) ec86419_2359_1_418 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_896 P) (Nat.add ec86419_2359_1_589 ec86419_2359_1_418) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec86419_2359_1_896 P) ec86419_2359_1_589 ec86419_2359_1_418 Bool.true Bool.true (ec86419_2359_1_1754 P)

theorem ec86419_2359_1_1756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_896 P) (Nat.add ec86419_2359_1_589 ec86419_2359_1_418) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1755 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec86419_2359_1_896 P) ec86419_2359_1_275 Bool.true (nat_lit 1345823743) (ec86419_2359_1_907 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec86419_2359_1_114 (nat_lit 0) ec86419_2359_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec86419_2359_1_896 P)) (ec86419_2359_1_894 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5383294996)) (ec86419_2359_1_1235 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec86419_2359_1_1758 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec86419_2359_1_629 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5383294996) ec86419_2359_1_98 (ec86419_2359_1_811 P) (Nat.add ec86419_2359_1_589 ec86419_2359_1_418) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec86419_2359_1_629 P) (nat_lit 0) ec86419_2359_1_297 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec86419_2359_1_896 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec86419_2359_1_896 P) (ec86419_2359_1_609 P) ec86419_2359_1_297 (ec86419_2359_1_894 P ec86419_2359_1_11 (ec86419_2359_1_609 P) ec86419_2359_1_410 (ec86419_2359_1_892 P))) (nat_lit 4) (@Eq.refl.{1} Bool Bool.true) (ec86419_2359_1_1756 P)

theorem ec86419_2359_1_1759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (ec86419_2359_1_609 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (ec86419_2359_1_606 P))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec86419_2359_1_609 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) (ec86419_2359_1_606 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_119 (ec86419_2359_1_609 P) (ec86419_2359_1_606 P) (ec86419_2359_1_1758 P)

theorem ec86419_2359_1_1760 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec86419_2359_1_926 P) (ec86419_2359_1_640 P) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec86419_2359_1_629 P) (ec86419_2359_1_674 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec86419_2359_1_629 P) (ec86419_2359_1_674 P)) (ec86419_2359_1_640 P) (ec86419_2359_1_926 P) (ec86419_2359_1_1759 P)

theorem ec86419_2359_1_1764 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1283 P) (Nat.add ec86419_2359_1_533 ec86419_2359_1_671) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1288 P ec86419_2359_1_196 (ec86419_2359_1_630 P) ec86419_2359_1_533 ec86419_2359_1_671 (ec86419_2359_1_1290 P ec86419_2359_1_114 ec86419_2359_1_489 (nat_lit 18446744073709551616) (ec86419_2359_1_1282 P (nat_lit 1) ec86419_2359_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 470391973879593566234300)) (ec86419_2359_1_1445 P))) (ec86419_2359_1_1419 P) (ec86419_2359_1_1762 P)

theorem ec86419_2359_1_1766 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1283 P) (Nat.mul (Nat.succ (nat_lit 6374)) ec86419_2359_1_858) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1287 P ec86419_2359_1_858 Bool.true (nat_lit 6374) (ec86419_2359_1_1764 P)

theorem ec86419_2359_1_1767 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1283 P) ec86419_2359_1_941 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1283 P) (Nat.add ec86419_2359_1_891 ec86419_2359_1_941) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1286 P ec86419_2359_1_891 ec86419_2359_1_941 Bool.true Bool.true (ec86419_2359_1_1766 P)

theorem ec86419_2359_1_1775 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1298 ec86419_2359_1_1335) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1736 P (ec86419_2359_1_1748 P)

theorem ec86419_2359_1_1776 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1368 P) (Nat.add ec86419_2359_1_1344 ec86419_2359_1_1357) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1740 P (ec86419_2359_1_1752 P)

theorem ec86419_2359_1_1777 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1421 ec86419_2359_1_1388) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1757 P (ec86419_2359_1_1775 P)

theorem ec86419_2359_1_1787 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1403 P) (Nat.add ec86419_2359_1_1426 ec86419_2359_1_1430) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1779 P (ec86419_2359_1_1777 P)

theorem ec86419_2359_1_1788 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec86419_2359_1_926 P) (ec86419_2359_1_640 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1732 P (ec86419_2359_1_1787 P)

theorem ec86419_2359_1_1789 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec86419_2359_1_629 P) (ec86419_2359_1_674 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1760 P (ec86419_2359_1_1788 P)

theorem ec86419_2359_1_1790 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec86419_2359_1_674 P) (ec86419_2359_1_629 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec86419_2359_1_629 P) (ec86419_2359_1_674 P) (ec86419_2359_1_1789 P)

theorem ec86419_2359_1_1791 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1283 P) (Nat.add ec86419_2359_1_676 ec86419_2359_1_581) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1288 P (ec86419_2359_1_674 P) (ec86419_2359_1_629 P) ec86419_2359_1_676 ec86419_2359_1_581 (ec86419_2359_1_1290 P (ec86419_2359_1_630 P) ec86419_2359_1_639 (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec86419_2359_1_1283 P) (ec86419_2359_1_606 P) ec86419_2359_1_639 (ec86419_2359_1_1281 P ec86419_2359_1_349 (ec86419_2359_1_606 P) (ec86419_2359_1_1242 P) (ec86419_2359_1_1284 P)))) (ec86419_2359_1_1282 P ec86419_2359_1_142 (ec86419_2359_1_609 P) (ec86419_2359_1_1071 P) (ec86419_2359_1_1427 P)) (ec86419_2359_1_1790 P)

theorem ec86419_2359_1_1792 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1283 P) (Nat.mul (Nat.succ (nat_lit 24)) ec86419_2359_1_923) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1287 P ec86419_2359_1_923 Bool.true (nat_lit 24) (ec86419_2359_1_1791 P)

theorem ec86419_2359_1_1793 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1283 P) (Nat.add ec86419_2359_1_891 ec86419_2359_1_941) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1767 P (ec86419_2359_1_1792 P)

theorem ec86419_2359_1_1794 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1283 P) (Nat.add ec86419_2359_1_942 ec86419_2359_1_1193) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1286 P ec86419_2359_1_942 ec86419_2359_1_1193 Bool.false Bool.true (ec86419_2359_1_1287 P ec86419_2359_1_920 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec86419_2359_1_1283 P) (ec86419_2359_1_606 P) (ec86419_2359_1_673 P) ec86419_2359_1_671 ec86419_2359_1_614 (ec86419_2359_1_1419 P) (ec86419_2359_1_1281 P ec86419_2359_1_298 (ec86419_2359_1_673 P) (ec86419_2359_1_1200 P) (ec86419_2359_1_1420 P)) (ec86419_2359_1_637 P))) (ec86419_2359_1_1793 P)

theorem ec86419_2359_1_1795 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1283 P) (Nat.add ec86419_2359_1_1205 ec86419_2359_1_1248) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec86419_2359_1_1501 P (ec86419_2359_1_1794 P)

theorem ec86419_2359_1_1796 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec86419_2359_1_925 P) (ec86419_2359_1_673 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 470391973879593566234300) ec86419_2359_1_468 (ec86419_2359_1_1268 P) (Nat.add ec86419_2359_1_1205 ec86419_2359_1_1248) (ec86419_2359_1_925 P) (ec86419_2359_1_673 P) (Nat.add ec86419_2359_1_562 ec86419_2359_1_546) (ec86419_2359_1_482 ec86419_2359_1_298) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec86419_2359_1_1283 P) (ec86419_2359_1_646 P) ec86419_2359_1_600 ec86419_2359_1_562 ec86419_2359_1_546 (ec86419_2359_1_1281 P ec86419_2359_1_102 (ec86419_2359_1_646 P) ec86419_2359_1_788 (ec86419_2359_1_1432 P)) (ec86419_2359_1_1289 P ec86419_2359_1_577 ec86419_2359_1_528 (nat_lit 4) (ec86419_2359_1_1281 P ec86419_2359_1_20 ec86419_2359_1_577 ec86419_2359_1_368 (ec86419_2359_1_1441 P)))) (ec86419_2359_1_1282 P ec86419_2359_1_298 (ec86419_2359_1_673 P) (ec86419_2359_1_1200 P) (ec86419_2359_1_1420 P)) (nat_lit 24) (@Eq.refl.{1} Bool Bool.true) (ec86419_2359_1_1795 P)

theorem ec86419_2359_1_1797 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec86419_2359_1_632 P) (ec86419_2359_1_641 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec86419_2359_1_632 P) (ec86419_2359_1_641 P)) (ec86419_2359_1_673 P) (ec86419_2359_1_925 P) (ec86419_2359_1_64 (nat_lit 4) (ec86419_2359_1_632 P) (ec86419_2359_1_605 P) (ec86419_2359_1_636 P)) (ec86419_2359_1_1796 P)

theorem ec86419_2359_1_1798 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec86419_2359_1_641 P) (ec86419_2359_1_632 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec86419_2359_1_632 P) (ec86419_2359_1_641 P) (ec86419_2359_1_1797 P)

theorem ec86419_2359_1_1799 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add ec86419_2359_1_790 ec86419_2359_1_786) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1398 P v (ec86419_2359_1_641 P) (ec86419_2359_1_632 P) ec86419_2359_1_790 ec86419_2359_1_786 (ec86419_2359_1_1402 P v (ec86419_2359_1_605 P) ec86419_2359_1_769 (nat_lit 16) (ec86419_2359_1_1393 P v ec86419_2359_1_518 (ec86419_2359_1_605 P) (ec86419_2359_1_1379 P v) (ec86419_2359_1_1443 P v))) (ec86419_2359_1_1442 P v) (ec86419_2359_1_1798 P)

theorem ec86419_2359_1_1800 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.mul (Nat.succ (nat_lit 2)) ec86419_2359_1_1098) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1401 P v ec86419_2359_1_1098 Bool.true (nat_lit 2) (ec86419_2359_1_1799 P v)

theorem ec86419_2359_1_1801 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add ec86419_2359_1_1171 ec86419_2359_1_1116) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1610 P v (ec86419_2359_1_1800 P v)

theorem ec86419_2359_1_1802 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add ec86419_2359_1_1132 ec86419_2359_1_1265) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1648 P v (ec86419_2359_1_1801 P v)

theorem ec86419_2359_1_1803 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add ec86419_2359_1_1292 ec86419_2359_1_1329) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1728 P v (ec86419_2359_1_1802 P v)

theorem ec86419_2359_1_1807 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec86419_2359_1_1395 P v) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (v : Real) ↦ ec86419_2359_1_1399 P v

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_NetworkExistence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

@[reducible] noncomputable def ec53021_2566_1_70 :
    Nat :=
  ec53021_2566_1_68 (nat_lit 1)

@[reducible] noncomputable def ec53021_2566_1_71 :
    Nat :=
  ec53021_2566_1_69 (nat_lit 1)

@[reducible] noncomputable def ec53021_2566_1_72 :
    Nat :=
  ec53021_2566_1_68 ec53021_2566_1_6

@[reducible] noncomputable def ec53021_2566_1_73 :
    Nat :=
  ec53021_2566_1_69 ec53021_2566_1_6

@[reducible] noncomputable def ec53021_2566_1_74 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_2566_1_70

@[reducible] noncomputable def ec53021_2566_1_75 :
    Nat :=
  Nat.mul (nat_lit 594) ec53021_2566_1_73

@[reducible] noncomputable def ec53021_2566_1_77 :
    Nat :=
  ec53021_2566_1_69 ec53021_2566_1_15

@[reducible] noncomputable def ec53021_2566_1_78 :
    Nat :=
  ec53021_2566_1_1 ec53021_2566_1_74

@[reducible] noncomputable def ec53021_2566_1_81 :
    Nat :=
  ec53021_2566_1_68 ec53021_2566_1_29

@[reducible] noncomputable def ec53021_2566_1_82 :
    Nat :=
  ec53021_2566_1_69 ec53021_2566_1_29

@[reducible] noncomputable def ec53021_2566_1_86 :
    Nat :=
  ec53021_2566_1_69 ec53021_2566_1_35

@[reducible] noncomputable def ec53021_2566_1_87 :
    Nat :=
  Nat.mul (nat_lit 8) ec53021_2566_1_81

@[reducible] noncomputable def ec53021_2566_1_88 :
    Nat :=
  ec53021_2566_1_68 ec53021_2566_1_35

@[reducible] noncomputable def ec53021_2566_1_89 :
    Nat :=
  ec53021_2566_1_69 ec53021_2566_1_43

@[reducible] noncomputable def ec53021_2566_1_90 :
    Nat :=
  ec53021_2566_1_68 ec53021_2566_1_43

@[reducible] noncomputable def ec53021_2566_1_91 :
    Nat :=
  ec53021_2566_1_68 ec53021_2566_1_46

@[reducible] noncomputable def ec53021_2566_1_92 :
    Nat :=
  Nat.mul (nat_lit 8) ec53021_2566_1_90

@[reducible] noncomputable def ec53021_2566_1_93 :
    Nat :=
  ec53021_2566_1_69 ec53021_2566_1_46

@[reducible] noncomputable def ec53021_2566_1_94 :
    Nat :=
  Nat.mul (nat_lit 196) ec53021_2566_1_89

@[reducible] noncomputable def ec53021_2566_1_95 :
    Nat :=
  ec53021_2566_1_68 ec53021_2566_1_50

@[reducible] noncomputable def ec53021_2566_1_99 :
    Nat :=
  ec53021_2566_1_69 ec53021_2566_1_51

@[reducible] noncomputable def ec53021_2566_1_100 :
    Nat :=
  ec53021_2566_1_68 ec53021_2566_1_51

@[reducible] noncomputable def ec53021_2566_1_102 :
    Nat :=
  ec53021_2566_1_69 ec53021_2566_1_52

@[reducible] noncomputable def ec53021_2566_1_103 :
    Nat :=
  ec53021_2566_1_68 ec53021_2566_1_52

@[reducible] noncomputable def ec53021_2566_1_104 :
    Nat :=
  ec53021_2566_1_69 ec53021_2566_1_60

@[reducible] noncomputable def ec53021_2566_1_106 :
    Nat :=
  ec53021_2566_1_68 ec53021_2566_1_60

@[reducible] noncomputable def ec53021_2566_1_108 :
    Nat :=
  Nat.mul (nat_lit 10) ec53021_2566_1_104

@[reducible] noncomputable def ec53021_2566_1_109 :
    Nat :=
  ec53021_2566_1_68 ec53021_2566_1_63

@[reducible] noncomputable def ec53021_2566_1_110 :
    Nat :=
  Nat.mul (nat_lit 3) ec53021_2566_1_104

@[reducible] noncomputable def ec53021_2566_1_111 :
    Nat :=
  ec53021_2566_1_69 ec53021_2566_1_63

@[reducible] noncomputable def ec53021_2566_1_112 :
    Nat :=
  ec53021_2566_1_68 ec53021_2566_1_64

@[reducible] noncomputable def ec53021_2566_1_113 :
    Nat :=
  ec53021_2566_1_69 ec53021_2566_1_64

@[reducible] noncomputable def ec53021_2566_1_114 :
    Nat :=
  ec53021_2566_1_69 ec53021_2566_1_65

@[reducible] noncomputable def ec53021_2566_1_115 :
    Nat :=
  ec53021_2566_1_68 ec53021_2566_1_65

@[reducible] noncomputable def ec53021_2566_1_116 :
    Nat :=
  Nat.mul (nat_lit 3) ec53021_2566_1_114

@[reducible] noncomputable def ec53021_2566_1_117 :
    Nat :=
  Nat.mul (nat_lit 10) ec53021_2566_1_114

@[reducible] noncomputable def ec53021_2566_1_121 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_2566_1_115

@[reducible] noncomputable def ec53021_2566_1_123 :
    Nat :=
  Nat.add ec53021_2566_1_71 ec53021_2566_1_72

@[reducible] noncomputable def ec53021_2566_1_124 :
    Nat :=
  ec53021_2566_1_1 ec53021_2566_1_123

@[reducible] noncomputable def ec53021_2566_1_125 :
    Nat :=
  Nat.add ec53021_2566_1_77 ec53021_2566_1_87

@[reducible] noncomputable def ec53021_2566_1_127 :
    Nat :=
  ec53021_2566_1_3 ec53021_2566_1_125

@[reducible] noncomputable def ec53021_2566_1_128 :
    Nat :=
  Nat.add ec53021_2566_1_82 ec53021_2566_1_92

@[reducible] noncomputable def ec53021_2566_1_129 :
    Nat :=
  Nat.add ec53021_2566_1_97 ec53021_2566_1_76

@[reducible] noncomputable def ec53021_2566_1_132 :
    Nat :=
  Nat.add ec53021_2566_1_94 ec53021_2566_1_88

@[reducible] noncomputable def ec53021_2566_1_136 :
    Nat :=
  ec53021_2566_1_3 ec53021_2566_1_129

@[reducible] noncomputable def ec53021_2566_1_137 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2047)) ec53021_2566_1_128

@[reducible] noncomputable def ec53021_2566_1_138 :
    Nat :=
  Nat.add ec53021_2566_1_73 ec53021_2566_1_106

@[reducible] noncomputable def ec53021_2566_1_139 :
    Nat :=
  Nat.add ec53021_2566_1_93 ec53021_2566_1_90

@[reducible] noncomputable def ec53021_2566_1_140 :
    Nat :=
  ec53021_2566_1_3 ec53021_2566_1_132

@[reducible] noncomputable def ec53021_2566_1_141 :
    Nat :=
  ec53021_2566_1_2 ec53021_2566_1_139

@[reducible] noncomputable def ec53021_2566_1_142 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 338687)) ec53021_2566_1_138

@[reducible] noncomputable def ec53021_2566_1_143 :
    Nat :=
  Nat.add ec53021_2566_1_86 ec53021_2566_1_102

@[reducible] noncomputable def ec53021_2566_1_144 :
    Nat :=
  Nat.add ec53021_2566_1_99 ec53021_2566_1_91

@[reducible] noncomputable def ec53021_2566_1_145 :
    Nat :=
  ec53021_2566_1_2 ec53021_2566_1_144

@[reducible] noncomputable def ec53021_2566_1_146 :
    Nat :=
  Nat.add ec53021_2566_1_75 ec53021_2566_1_121

@[reducible] noncomputable def ec53021_2566_1_147 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1322)) ec53021_2566_1_146

@[reducible] noncomputable def ec53021_2566_1_148 :
    Nat :=
  Nat.add ec53021_2566_1_78 ec53021_2566_1_124

@[reducible] noncomputable def ec53021_2566_1_149 :
    Nat :=
  Nat.add ec53021_2566_1_108 ec53021_2566_1_111

@[reducible] noncomputable def ec53021_2566_1_150 :
    Nat :=
  Nat.add ec53021_2566_1_110 ec53021_2566_1_113

@[reducible] noncomputable def ec53021_2566_1_151 :
    Nat :=
  Nat.add ec53021_2566_1_117 ec53021_2566_1_109

@[reducible] noncomputable def ec53021_2566_1_153 :
    Nat :=
  Nat.add ec53021_2566_1_116 ec53021_2566_1_112

@[reducible] noncomputable def ec53021_2566_1_154 :
    Nat :=
  ec53021_2566_1_2 ec53021_2566_1_151

@[reducible] noncomputable def ec53021_2566_1_155 :
    Nat :=
  ec53021_2566_1_3 ec53021_2566_1_153

@[reducible] noncomputable def ec53021_2566_1_156 :
    Nat :=
  Nat.add ec53021_2566_1_143 ec53021_2566_1_95

@[reducible] noncomputable def ec53021_2566_1_157 :
    Nat :=
  ec53021_2566_1_3 ec53021_2566_1_156

@[reducible] noncomputable def ec53021_2566_1_159 :
    Nat :=
  Nat.add ec53021_2566_1_149 ec53021_2566_1_100

@[reducible] noncomputable def ec53021_2566_1_160 :
    Nat :=
  ec53021_2566_1_2 ec53021_2566_1_159

@[reducible] noncomputable def ec53021_2566_1_161 :
    Nat :=
  Nat.add ec53021_2566_1_150 ec53021_2566_1_103

@[reducible] noncomputable def ec53021_2566_1_162 :
    Nat :=
  ec53021_2566_1_3 ec53021_2566_1_161

@[reducible] noncomputable def ec53021_2566_1_163 :
    Nat :=
  Nat.add ec53021_2566_1_127 ec53021_2566_1_140

@[reducible] noncomputable def ec53021_2566_1_166 :
    Nat :=
  Nat.add ec53021_2566_1_137 ec53021_2566_1_145

@[reducible] noncomputable def ec53021_2566_1_167 :
    Nat :=
  Nat.add ec53021_2566_1_136 ec53021_2566_1_148

@[reducible] noncomputable def ec53021_2566_1_168 :
    Nat :=
  Nat.add ec53021_2566_1_142 ec53021_2566_1_154

@[reducible] noncomputable def ec53021_2566_1_169 :
    Nat :=
  Nat.add ec53021_2566_1_155 ec53021_2566_1_147

@[reducible] noncomputable def ec53021_2566_1_171 :
    Nat :=
  Nat.add ec53021_2566_1_141 ec53021_2566_1_157

@[reducible] noncomputable def ec53021_2566_1_175 :
    Nat :=
  Nat.add ec53021_2566_1_160 ec53021_2566_1_162

@[reducible] noncomputable def ec53021_2566_1_177 :
    Nat :=
  Nat.add ec53021_2566_1_163 ec53021_2566_1_166

@[reducible] noncomputable def ec53021_2566_1_181 :
    Nat :=
  Nat.add ec53021_2566_1_169 ec53021_2566_1_171

@[reducible] noncomputable def ec53021_2566_1_197 :
    Nat :=
  Nat.add ec53021_2566_1_175 ec53021_2566_1_168

@[reducible] noncomputable def ec53021_2566_1_198 :
    Nat :=
  Nat.add ec53021_2566_1_167 ec53021_2566_1_177

theorem ec53021_2566_1_199 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2566_1_11) ec53021_2566_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53021_2566_1_11)) (Nat.mul n ec53021_2566_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_192 P ec53021_2566_1_11 ec53021_2566_1_104

theorem ec53021_2566_1_200 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2566_1_9) ec53021_2566_1_114 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53021_2566_1_9)) (Nat.mul n ec53021_2566_1_114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_192 P ec53021_2566_1_9 ec53021_2566_1_114

@[reducible] noncomputable def ec53021_2566_1_201 :
    Nat :=
  Nat.add ec53021_2566_1_197 ec53021_2566_1_181

theorem ec53021_2566_1_222 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53021_2566_1_61 P)) ec53021_2566_1_87 → @Eq.{1} Real (ec53021_2566_1_85 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53021_2566_1_61 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_77 ec53021_2566_1_87) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_194 P (ec53021_2566_1_85 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53021_2566_1_61 P)) ec53021_2566_1_77 ec53021_2566_1_87 (ec53021_2566_1_187 P ec53021_2566_1_15 (ec53021_2566_1_85 P) ec53021_2566_1_83 (ec53021_2566_1_217 P))

theorem ec53021_2566_1_225 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_2566_1_59)) (Nat.mul (nat_lit 594) ec53021_2566_1_73) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_192 P ec53021_2566_1_59 ec53021_2566_1_73 (nat_lit 594) (ec53021_2566_1_220 P)

theorem ec53021_2566_1_226 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) ec53021_2566_1_11 ec53021_2566_1_106 → @Eq.{1} Real ec53021_2566_1_11 ec53021_2566_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_73 ec53021_2566_1_106) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_190 P ec53021_2566_1_59 ec53021_2566_1_11 ec53021_2566_1_73 ec53021_2566_1_106 (ec53021_2566_1_220 P)

theorem ec53021_2566_1_227 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) ec53021_2566_1_59 ec53021_2566_1_72 → @Eq.{1} Real ec53021_2566_1_59 ec53021_2566_1_26 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_71 ec53021_2566_1_72) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_190 P ec53021_2566_1_26 ec53021_2566_1_59 ec53021_2566_1_71 ec53021_2566_1_72 (ec53021_2566_1_223 P)

theorem ec53021_2566_1_228 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_2566_1_9) ec53021_2566_1_121 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_2566_1_59) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_2566_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_75 ec53021_2566_1_121) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_189 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_2566_1_59) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_2566_1_9) ec53021_2566_1_75 ec53021_2566_1_121 (ec53021_2566_1_225 P)

theorem ec53021_2566_1_229 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2566_1_26 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add (nat_lit 0) ec53021_2566_1_70) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_193 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2566_1_26 (nat_lit 0) ec53021_2566_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_2566_1_183 P)) (ec53021_2566_1_224 P)

theorem ec53021_2566_1_230 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add (nat_lit 0) ec53021_2566_1_70) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_229 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec53021_2566_1_231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.mul (Nat.succ (nat_lit 1124549)) ec53021_2566_1_74) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_191 P ec53021_2566_1_74 Bool.true (nat_lit 1124549) (ec53021_2566_1_230 P)

theorem ec53021_2566_1_232 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) ec53021_2566_1_124 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_78 ec53021_2566_1_124) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_195 P ec53021_2566_1_78 ec53021_2566_1_124 Bool.true Bool.false (ec53021_2566_1_231 P)

theorem ec53021_2566_1_233 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2566_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2566_1_24 ec53021_2566_1_8) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_150 ec53021_2566_1_103) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_190 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2566_1_24 ec53021_2566_1_8) ec53021_2566_1_12 ec53021_2566_1_150 ec53021_2566_1_103 (ec53021_2566_1_188 P ec53021_2566_1_24 ec53021_2566_1_8 ec53021_2566_1_110 ec53021_2566_1_113 (ec53021_2566_1_199 P (nat_lit 3) (ec53021_2566_1_208 P)) (ec53021_2566_1_187 P ec53021_2566_1_64 ec53021_2566_1_8 (ec53021_2566_1_179 P) (ec53021_2566_1_202 P))) (ec53021_2566_1_186 P ec53021_2566_1_52 ec53021_2566_1_12 (ec53021_2566_1_174 P) (ec53021_2566_1_209 P))

theorem ec53021_2566_1_234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_150 ec53021_2566_1_103) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_233 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec53021_2566_1_235 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_2566_1_59) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_2566_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_75 ec53021_2566_1_121) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_228 P (ec53021_2566_1_196 P ec53021_2566_1_9 ec53021_2566_1_115 (nat_lit 256) (ec53021_2566_1_186 P ec53021_2566_1_65 ec53021_2566_1_9 (ec53021_2566_1_180 P) (ec53021_2566_1_184 P)))

theorem ec53021_2566_1_236 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_75 ec53021_2566_1_121) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_235 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec53021_2566_1_237 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2566_1_84 ec53021_2566_1_10 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_99 ec53021_2566_1_91) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_190 P ec53021_2566_1_10 ec53021_2566_1_84 ec53021_2566_1_99 ec53021_2566_1_91 (ec53021_2566_1_187 P ec53021_2566_1_51 ec53021_2566_1_10 (ec53021_2566_1_173 P) (ec53021_2566_1_210 P)) (ec53021_2566_1_186 P ec53021_2566_1_46 ec53021_2566_1_84 (ec53021_2566_1_164 P) (ec53021_2566_1_212 P))

theorem ec53021_2566_1_238 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_99 ec53021_2566_1_91) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_237 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec53021_2566_1_79 Bool.false (nat_lit 10000000000) (nat_lit 1) ec53021_2566_1_66)

theorem ec53021_2566_1_239 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_2566_1_161) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_191 P ec53021_2566_1_161 Bool.false (nat_lit 255) (ec53021_2566_1_234 P)

theorem ec53021_2566_1_240 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.mul (Nat.succ (nat_lit 1322)) ec53021_2566_1_146) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_191 P ec53021_2566_1_146 Bool.false (nat_lit 1322) (ec53021_2566_1_236 P)

theorem ec53021_2566_1_241 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2566_1_62 P) ec53021_2566_1_12)) (Nat.add ec53021_2566_1_86 ec53021_2566_1_102) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_188 P (ec53021_2566_1_62 P) ec53021_2566_1_12 ec53021_2566_1_86 ec53021_2566_1_102 (ec53021_2566_1_187 P ec53021_2566_1_35 (ec53021_2566_1_62 P) (ec53021_2566_1_152 P) (ec53021_2566_1_215 P)) (ec53021_2566_1_187 P ec53021_2566_1_52 ec53021_2566_1_12 (ec53021_2566_1_174 P) (ec53021_2566_1_209 P))

theorem ec53021_2566_1_242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.mul (Nat.succ (nat_lit 33791)) ec53021_2566_1_144) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_191 P ec53021_2566_1_144 Bool.false (nat_lit 33791) (ec53021_2566_1_238 P)

theorem ec53021_2566_1_243 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2566_1_183 P) (ec53021_2566_1_101 P) ec53021_2566_1_95 → @Eq.{1} Real (ec53021_2566_1_101 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2566_1_62 P) ec53021_2566_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_143 ec53021_2566_1_95) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_190 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2566_1_62 P) ec53021_2566_1_12) (ec53021_2566_1_101 P) ec53021_2566_1_143 ec53021_2566_1_95 (ec53021_2566_1_241 P)

theorem ec53021_2566_1_244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2566_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2566_1_27 ec53021_2566_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_149 ec53021_2566_1_100) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_190 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2566_1_27 ec53021_2566_1_13) ec53021_2566_1_10 ec53021_2566_1_149 ec53021_2566_1_100 (ec53021_2566_1_188 P ec53021_2566_1_27 ec53021_2566_1_13 ec53021_2566_1_108 ec53021_2566_1_111 (ec53021_2566_1_199 P (nat_lit 10) (ec53021_2566_1_208 P)) (ec53021_2566_1_187 P ec53021_2566_1_63 ec53021_2566_1_13 (ec53021_2566_1_178 P) (ec53021_2566_1_206 P))) (ec53021_2566_1_186 P ec53021_2566_1_51 ec53021_2566_1_10 (ec53021_2566_1_173 P) (ec53021_2566_1_210 P))

theorem ec53021_2566_1_245 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_149 ec53021_2566_1_100) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_244 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec53021_2566_1_246 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2566_1_11 ec53021_2566_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_73 ec53021_2566_1_106) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_226 P (ec53021_2566_1_186 P ec53021_2566_1_60 ec53021_2566_1_11 (ec53021_2566_1_176 P) (ec53021_2566_1_207 P))

theorem ec53021_2566_1_247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_73 ec53021_2566_1_106) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_246 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec53021_2566_1_248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.mul (Nat.succ (nat_lit 338687)) ec53021_2566_1_138) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_191 P ec53021_2566_1_138 Bool.false (nat_lit 338687) (ec53021_2566_1_247 P)

theorem ec53021_2566_1_249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.mul (Nat.succ (nat_lit 33791)) ec53021_2566_1_159) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_191 P ec53021_2566_1_159 Bool.false (nat_lit 33791) (ec53021_2566_1_245 P)

theorem ec53021_2566_1_250 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec53021_2566_1_84 (ec53021_2566_1_21 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_93 ec53021_2566_1_90) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_189 P ec53021_2566_1_84 (ec53021_2566_1_21 P) ec53021_2566_1_93 ec53021_2566_1_90 (ec53021_2566_1_187 P ec53021_2566_1_46 ec53021_2566_1_84 (ec53021_2566_1_164 P) (ec53021_2566_1_212 P)) (ec53021_2566_1_214 P)

theorem ec53021_2566_1_251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) ec53021_2566_1_154 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_142 ec53021_2566_1_154) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_195 P ec53021_2566_1_142 ec53021_2566_1_154 Bool.false Bool.false (ec53021_2566_1_248 P)

theorem ec53021_2566_1_252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) ec53021_2566_1_162 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_160 ec53021_2566_1_162) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_195 P ec53021_2566_1_160 ec53021_2566_1_162 Bool.false Bool.false (ec53021_2566_1_249 P)

theorem ec53021_2566_1_253 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec53021_2566_1_101 P) (ec53021_2566_1_85 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_97 ec53021_2566_1_76) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_193 P (ec53021_2566_1_101 P) (ec53021_2566_1_85 P) ec53021_2566_1_97 ec53021_2566_1_76 (ec53021_2566_1_187 P ec53021_2566_1_50 (ec53021_2566_1_101 P) (ec53021_2566_1_170 P) (ec53021_2566_1_211 P)) (ec53021_2566_1_186 P ec53021_2566_1_15 (ec53021_2566_1_85 P) ec53021_2566_1_83 (ec53021_2566_1_217 P))

theorem ec53021_2566_1_254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_93 ec53021_2566_1_90) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_250 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec53021_2566_1_79 (ec53021_2566_1_7 P) (ec53021_2566_1_5 P) ec53021_2566_1_204)

theorem ec53021_2566_1_255 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2566_1_62 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 196) (ec53021_2566_1_21 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_94 ec53021_2566_1_88) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_190 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 196) (ec53021_2566_1_21 P)) (ec53021_2566_1_62 P) ec53021_2566_1_94 ec53021_2566_1_88 (ec53021_2566_1_192 P (ec53021_2566_1_21 P) ec53021_2566_1_89 (nat_lit 196) (ec53021_2566_1_187 P ec53021_2566_1_43 (ec53021_2566_1_21 P) (ec53021_2566_1_158 P) (ec53021_2566_1_213 P))) (ec53021_2566_1_186 P ec53021_2566_1_35 (ec53021_2566_1_62 P) (ec53021_2566_1_152 P) (ec53021_2566_1_215 P))

theorem ec53021_2566_1_256 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_94 ec53021_2566_1_88) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_255 P (ec53021_2566_1_47 P).2.1

theorem ec53021_2566_1_257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.mul (Nat.succ (nat_lit 33791)) ec53021_2566_1_139) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_191 P ec53021_2566_1_139 Bool.false (nat_lit 33791) (ec53021_2566_1_254 P)

theorem ec53021_2566_1_258 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_2566_1_132) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_191 P ec53021_2566_1_132 Bool.false (nat_lit 255) (ec53021_2566_1_256 P)

theorem ec53021_2566_1_259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2566_1_61 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53021_2566_1_21 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_82 ec53021_2566_1_92) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_194 P (ec53021_2566_1_61 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53021_2566_1_21 P)) ec53021_2566_1_82 ec53021_2566_1_92 (ec53021_2566_1_187 P ec53021_2566_1_29 (ec53021_2566_1_61 P) (ec53021_2566_1_131 P) (ec53021_2566_1_216 P)) (ec53021_2566_1_196 P (ec53021_2566_1_21 P) ec53021_2566_1_90 (nat_lit 8) (ec53021_2566_1_214 P))

theorem ec53021_2566_1_260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_82 ec53021_2566_1_92) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_259 P (ec53021_2566_1_20 P ec53021_2566_1_18 (@Eq.refl.{1} Bool Bool.true)).2.2.1

theorem ec53021_2566_1_261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) ec53021_2566_1_157 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_141 ec53021_2566_1_157) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_195 P ec53021_2566_1_141 ec53021_2566_1_157 Bool.false Bool.false (ec53021_2566_1_257 P)

theorem ec53021_2566_1_262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.mul (Nat.succ (nat_lit 2047)) ec53021_2566_1_128) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_191 P ec53021_2566_1_128 Bool.false (nat_lit 2047) (ec53021_2566_1_260 P)

theorem ec53021_2566_1_263 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) ec53021_2566_1_145 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_137 ec53021_2566_1_145) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_195 P ec53021_2566_1_137 ec53021_2566_1_145 Bool.false Bool.false (ec53021_2566_1_262 P)

theorem ec53021_2566_1_264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2566_1_85 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53021_2566_1_61 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_77 ec53021_2566_1_87) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_222 P (ec53021_2566_1_196 P (ec53021_2566_1_61 P) ec53021_2566_1_81 (nat_lit 8) (ec53021_2566_1_186 P ec53021_2566_1_29 (ec53021_2566_1_61 P) (ec53021_2566_1_131 P) (ec53021_2566_1_216 P)))

theorem ec53021_2566_1_265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_77 ec53021_2566_1_87) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_264 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec53021_2566_1_58 P) ec53021_2566_1_18 (@Eq.refl.{1} Bool Bool.true)).2.2.1

theorem ec53021_2566_1_266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_155 ec53021_2566_1_147) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_195 P ec53021_2566_1_155 ec53021_2566_1_147 Bool.false Bool.false (ec53021_2566_1_191 P ec53021_2566_1_153 Bool.false (nat_lit 255) (ec53021_2566_1_190 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec53021_2566_1_9) ec53021_2566_1_8 ec53021_2566_1_116 ec53021_2566_1_112 (ec53021_2566_1_200 P (nat_lit 3) (ec53021_2566_1_203 P)) (ec53021_2566_1_186 P ec53021_2566_1_64 ec53021_2566_1_8 (ec53021_2566_1_179 P) (ec53021_2566_1_202 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 125) (nat_lit 3) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))) (ec53021_2566_1_240 P)

theorem ec53021_2566_1_267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_2566_1_125) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_191 P ec53021_2566_1_125 Bool.false (nat_lit 255) (ec53021_2566_1_265 P)

theorem ec53021_2566_1_268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) ec53021_2566_1_171 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_169 ec53021_2566_1_171) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_195 P ec53021_2566_1_169 ec53021_2566_1_171 Bool.false Bool.false (ec53021_2566_1_266 P)

theorem ec53021_2566_1_269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2566_1_101 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2566_1_62 P) ec53021_2566_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_143 ec53021_2566_1_95) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_243 P (ec53021_2566_1_186 P ec53021_2566_1_50 (ec53021_2566_1_101 P) (ec53021_2566_1_170 P) (ec53021_2566_1_211 P))

theorem ec53021_2566_1_270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) ec53021_2566_1_140 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_127 ec53021_2566_1_140) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_195 P ec53021_2566_1_127 ec53021_2566_1_140 Bool.false Bool.false (ec53021_2566_1_267 P)

theorem ec53021_2566_1_271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2566_1_59 ec53021_2566_1_26 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_71 ec53021_2566_1_72) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_227 P (ec53021_2566_1_221 P)

theorem ec53021_2566_1_272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_71 ec53021_2566_1_72) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_271 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53021_2566_1_59 ec53021_2566_1_26 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

theorem ec53021_2566_1_273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.mul (Nat.succ (nat_lit 1124549)) ec53021_2566_1_123) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_191 P ec53021_2566_1_123 Bool.false (nat_lit 1124549) (ec53021_2566_1_272 P)

theorem ec53021_2566_1_274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_142 ec53021_2566_1_154) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_251 P (ec53021_2566_1_191 P ec53021_2566_1_151 Bool.false (nat_lit 33791) (ec53021_2566_1_190 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec53021_2566_1_9) ec53021_2566_1_13 ec53021_2566_1_117 ec53021_2566_1_109 (ec53021_2566_1_200 P (nat_lit 10) (ec53021_2566_1_203 P)) (ec53021_2566_1_186 P ec53021_2566_1_63 ec53021_2566_1_13 (ec53021_2566_1_178 P) (ec53021_2566_1_206 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))))

theorem ec53021_2566_1_275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_143 ec53021_2566_1_95) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_269 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec53021_2566_1_98 P) (ec53021_2566_1_57 P) Bool.false (nat_lit 1000) (nat_lit 1) (ec53021_2566_1_96 P) (@Eq.refl.{1} Bool Bool.true)).1 (ec53021_2566_1_205 P))

theorem ec53021_2566_1_276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_2566_1_156) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_191 P ec53021_2566_1_156 Bool.false (nat_lit 255) (ec53021_2566_1_275 P)

theorem ec53021_2566_1_277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_160 ec53021_2566_1_162) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_252 P (ec53021_2566_1_239 P)

theorem ec53021_2566_1_278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) ec53021_2566_1_168 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_175 ec53021_2566_1_168) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_195 P ec53021_2566_1_175 ec53021_2566_1_168 Bool.false Bool.false (ec53021_2566_1_277 P)

theorem ec53021_2566_1_279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_137 ec53021_2566_1_145) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_263 P (ec53021_2566_1_242 P)

theorem ec53021_2566_1_280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_78 ec53021_2566_1_124) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_232 P (ec53021_2566_1_273 P)

theorem ec53021_2566_1_281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_127 ec53021_2566_1_140) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_270 P (ec53021_2566_1_258 P)

theorem ec53021_2566_1_282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) ec53021_2566_1_166 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_163 ec53021_2566_1_166) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_195 P ec53021_2566_1_163 ec53021_2566_1_166 Bool.false Bool.false (ec53021_2566_1_281 P)

theorem ec53021_2566_1_283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_141 ec53021_2566_1_157) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_261 P (ec53021_2566_1_276 P)

theorem ec53021_2566_1_284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_175 ec53021_2566_1_168) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_278 P (ec53021_2566_1_274 P)

theorem ec53021_2566_1_285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) ec53021_2566_1_181 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_197 ec53021_2566_1_181) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_195 P ec53021_2566_1_197 ec53021_2566_1_181 Bool.false Bool.false (ec53021_2566_1_284 P)

theorem ec53021_2566_1_286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_169 ec53021_2566_1_171) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_268 P (ec53021_2566_1_283 P)

theorem ec53021_2566_1_287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_163 ec53021_2566_1_166) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_282 P (ec53021_2566_1_279 P)

theorem ec53021_2566_1_288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2566_1_183 P) (Nat.add ec53021_2566_1_197 ec53021_2566_1_181) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2566_1_285 P (ec53021_2566_1_286 P)

theorem ec53021_2566_1_289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (@LE.le.{0} Real Real.instLE (ec53021_2566_1_80 P) (ec53021_2566_1_98 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (@LE.le.{0} Real Real.instLE (ec53021_2566_1_80 P) (ec53021_2566_1_98 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 12325424) ec53021_2566_1_67 (ec53021_2566_1_182 P) (Nat.add ec53021_2566_1_198 ec53021_2566_1_201) (ec53021_2566_1_195 P ec53021_2566_1_198 ec53021_2566_1_201 Bool.true Bool.false (ec53021_2566_1_195 P ec53021_2566_1_167 ec53021_2566_1_177 Bool.true Bool.false (ec53021_2566_1_195 P ec53021_2566_1_136 ec53021_2566_1_148 Bool.true Bool.true (ec53021_2566_1_191 P ec53021_2566_1_129 Bool.true (nat_lit 255) (ec53021_2566_1_253 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec53021_2566_1_98 P) (ec53021_2566_1_80 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53021_2566_1_80 P) (ec53021_2566_1_98 P) h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4004) ec53021_2566_1_16 (ec53021_2566_1_126 P) (Nat.add ec53021_2566_1_48 ec53021_2566_1_53) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2566_1_98 P) (nat_lit 0) (ec53021_2566_1_25 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53021_2566_1_134 P)) (ec53021_2566_1_135 P (nat_lit 1) (ec53021_2566_1_98 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec53021_2566_1_172 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_2566_1_134 P) ec53021_2566_1_48 ec53021_2566_1_53 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_2566_1_134 P) ec53021_2566_1_39 Bool.true (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_2566_1_134 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2566_1_57 P) (nat_lit 0) ec53021_2566_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_2566_1_134 P)) (ec53021_2566_1_133 P ec53021_2566_1_0 (ec53021_2566_1_57 P) (ec53021_2566_1_105 P) (ec53021_2566_1_130 P)) (ec53021_2566_1_205 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_2566_1_134 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec53021_2566_1_57 P)) (ec53021_2566_1_98 P) ec53021_2566_1_40 ec53021_2566_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_2566_1_134 P) (ec53021_2566_1_57 P) ec53021_2566_1_34 (nat_lit 1000) (ec53021_2566_1_135 P ec53021_2566_1_0 (ec53021_2566_1_57 P) (ec53021_2566_1_105 P) (ec53021_2566_1_130 P))) (ec53021_2566_1_133 P (nat_lit 1) (ec53021_2566_1_98 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec53021_2566_1_172 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53021_2566_1_98 P) (ec53021_2566_1_57 P) Bool.false (nat_lit 1000) (nat_lit 0) (ec53021_2566_1_96 P)))))))) (ec53021_2566_1_280 P)) (ec53021_2566_1_287 P)) (ec53021_2566_1_288 P)) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma start_big : (P.σ.S ^ 8)^8 ≤ start P := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec53021_2566_1_80 P) (ec53021_2566_1_98 P)) (ec53021_2566_1_289 P))

variable {P} (r : Plan P)

namespace Plan

theorem ec53021_2689_1_246 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.mul (Nat.succ (nat_lit 589823999999)) ec53021_2689_1_162) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_208 P r ec53021_2689_1_162 Bool.false (nat_lit 589823999999) (ec53021_2689_1_240 P r)

theorem ec53021_2689_1_251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) ec53021_2689_1_174 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_164 ec53021_2689_1_174) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_206 P r ec53021_2689_1_164 ec53021_2689_1_174 Bool.false Bool.false (ec53021_2689_1_246 P r)

theorem ec53021_2689_1_277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2689_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2689_1_69 ec53021_2689_1_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_203 P r ec53021_2689_1_1 ec53021_2689_1_12 ec53021_2689_1_36 (ec53021_2689_1_270 P r)

theorem ec53021_2689_1_301 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2689_1_22 ec53021_2689_1_12)) (Nat.add ec53021_2689_1_131 ec53021_2689_1_78) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_2689_1_201 P r) ec53021_2689_1_22 ec53021_2689_1_12 ec53021_2689_1_131 ec53021_2689_1_78 (ec53021_2689_1_212 P r ec53021_2689_1_10 ec53021_2689_1_130 (nat_lit 6) (ec53021_2689_1_203 P r ec53021_2689_1_67 ec53021_2689_1_10 (ec53021_2689_1_196 P r) (ec53021_2689_1_200 P r))) (ec53021_2689_1_277 P r)

theorem ec53021_2689_1_306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2689_1_201 P r) ec53021_2689_1_9 ec53021_2689_1_127 → @Eq.{1} Real ec53021_2689_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2689_1_22 ec53021_2689_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_147 ec53021_2689_1_127) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_209 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2689_1_22 ec53021_2689_1_12) ec53021_2689_1_9 ec53021_2689_1_147 ec53021_2689_1_127 (ec53021_2689_1_301 P r)

theorem ec53021_2689_1_312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_2689_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2689_1_22 ec53021_2689_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_147 ec53021_2689_1_127) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_306 P r (ec53021_2689_1_202 P r ec53021_2689_1_65 ec53021_2689_1_9 (ec53021_2689_1_195 P r) (ec53021_2689_1_217 P r))

theorem ec53021_2689_1_313 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_147 ec53021_2689_1_127) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_312 P r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec53021_2689_1_315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.mul (Nat.succ (nat_lit 589823999999)) ec53021_2689_1_172) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_208 P r ec53021_2689_1_172 Bool.false (nat_lit 589823999999) (ec53021_2689_1_313 P r)

theorem ec53021_2689_1_339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_164 ec53021_2689_1_174) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_251 P r (ec53021_2689_1_315 P r)

theorem ec53021_2689_1_351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_146 ec53021_2689_1_186) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_316 P r (ec53021_2689_1_339 P r)

theorem ec53021_2689_1_359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_180 ec53021_2689_1_192) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_347 P r (ec53021_2689_1_351 P r)

theorem ec53021_2689_1_360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_189 ec53021_2689_1_198) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_358 P r (ec53021_2689_1_359 P r)

theorem ec53021_2689_1_361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) ec53021_2689_1_215 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add ec53021_2689_1_214 ec53021_2689_1_215) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_206 P r ec53021_2689_1_214 ec53021_2689_1_215 Bool.true Bool.true (ec53021_2689_1_360 P r)

theorem ec53021_2689_1_363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_206 P r

theorem ec53021_2689_1_364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2689_1_201 P r) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_2689_1_208 P r

theorem ec53021_2689_1_366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), Not (@LE.le.{0} Real Real.instLE (ec53021_2689_1_2 P r) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (h : Not (@LE.le.{0} Real Real.instLE (ec53021_2689_1_2 P r) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 119548600561724) ec53021_2689_1_69 (ec53021_2689_1_197 P r) (Nat.add ec53021_2689_1_214 ec53021_2689_1_215) (ec53021_2689_1_361 P r (ec53021_2689_1_357 P r (ec53021_2689_1_354 P r (ec53021_2689_1_363 P r ec53021_2689_1_158 ec53021_2689_1_185 Bool.true Bool.false (ec53021_2689_1_364 P r ec53021_2689_1_155 Bool.true (nat_lit 99) (ec53021_2689_1_269 P r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec53021_2689_1_362 P r) (ec53021_2689_1_365 P r h) (ec53021_2689_1_120 P)))) (ec53021_2689_1_363 P r ec53021_2689_1_165 ec53021_2689_1_171 Bool.false Bool.false (ec53021_2689_1_364 P r ec53021_2689_1_163 Bool.false (nat_lit 99) (ec53021_2689_1_233 P r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53021_2689_1_362 P r) (ec53021_2689_1_122 P) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.pad_hi P r) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec53021_2689_1_362 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec53021_2689_1_120 P)) (ec53021_2689_1_365 P r h))))) (ec53021_2689_1_333 P r)))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma pad_le : r.pad ≤ P.H := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec53021_2689_1_2 P r) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (ec53021_2689_1_366 P r))

theorem ec53021_3397_1_10 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1

theorem ec53021_3397_1_48 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_7 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3397_1_7 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_7 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3397_1_7 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3397_1_7 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3397_1_7 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_7 P) → @LE.le.{0} Real Real.instLE (ec53021_3397_1_7 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3397_1_7 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53021_3397_1_7 P)

@[reducible] noncomputable def ec53021_3397_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_45

@[reducible] noncomputable def ec53021_3397_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_39

@[reducible] noncomputable def ec53021_3397_1_59 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_45

@[reducible] noncomputable def ec53021_3397_1_64 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_39

@[reducible] noncomputable def ec53021_3397_1_72 :
    Nat :=
  ec53021_3397_1_58 (nat_lit 1)

@[reducible] noncomputable def ec53021_3397_1_77 :
    Nat :=
  ec53021_3397_1_64 (nat_lit 1)

@[reducible] noncomputable def ec53021_3397_1_78 :
    Nat :=
  ec53021_3397_1_56 (nat_lit 1)

@[reducible] noncomputable def ec53021_3397_1_82 :
    Nat :=
  ec53021_3397_1_59 (nat_lit 1)

@[reducible] noncomputable def ec53021_3397_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_68

@[reducible] noncomputable def ec53021_3397_1_88 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_75

@[reducible] noncomputable def ec53021_3397_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_81

@[reducible] noncomputable def ec53021_3397_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_84

@[reducible] noncomputable def ec53021_3397_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_76

@[reducible] noncomputable def ec53021_3397_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_81

@[reducible] noncomputable def ec53021_3397_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_84

@[reducible] noncomputable def ec53021_3397_1_101 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_75

@[reducible] noncomputable def ec53021_3397_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_68

@[reducible] noncomputable def ec53021_3397_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_76

@[reducible] noncomputable def ec53021_3397_1_109 :
    Nat :=
  ec53021_3397_1_56 ec53021_3397_1_20

@[reducible] noncomputable def ec53021_3397_1_110 :
    Nat :=
  ec53021_3397_1_105 (nat_lit 1)

theorem ec53021_3397_1_112 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53021_3397_1_81), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 s ec53021_3397_1_81 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec53021_3397_1_81

@[reducible] noncomputable def ec53021_3397_1_113 :
    Nat :=
  ec53021_3397_1_101 (nat_lit 1)

theorem ec53021_3397_1_115 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53021_3397_1_81) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3397_1_81 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_81 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec53021_3397_1_81

theorem ec53021_3397_1_117 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53021_3397_1_81) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3397_1_81 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3397_1_81 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec53021_3397_1_81 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3397_1_81 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec53021_3397_1_81

@[reducible] noncomputable def ec53021_3397_1_118 :
    Nat :=
  ec53021_3397_1_94 (nat_lit 1)

theorem ec53021_3397_1_119 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53021_3397_1_81) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3397_1_81 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_81 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec53021_3397_1_81

@[reducible] noncomputable def ec53021_3397_1_120 :
    Nat :=
  ec53021_3397_1_95 (nat_lit 1)

@[reducible] noncomputable def ec53021_3397_1_121 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec53021_3397_1_77

@[reducible] noncomputable def ec53021_3397_1_122 :
    Nat :=
  ec53021_3397_1_86 (nat_lit 1)

@[reducible] noncomputable def ec53021_3397_1_123 :
    Nat :=
  ec53021_3397_1_97 (nat_lit 1)

@[reducible] noncomputable def ec53021_3397_1_124 :
    Nat :=
  ec53021_3397_1_103 (nat_lit 1)

@[reducible] noncomputable def ec53021_3397_1_125 :
    Nat :=
  Nat.mul (nat_lit 70) ec53021_3397_1_82

@[reducible] noncomputable def ec53021_3397_1_126 :
    Nat :=
  ec53021_3397_1_88 (nat_lit 1)

@[reducible] noncomputable def ec53021_3397_1_127 :
    Nat :=
  ec53021_3397_1_89 (nat_lit 1)

@[reducible] noncomputable def ec53021_3397_1_130 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3397_1_72

@[reducible] noncomputable def ec53021_3397_1_132 :
    Nat :=
  ec53021_3397_1_93 (nat_lit 1)

@[reducible] noncomputable def ec53021_3397_1_133 :
    Nat :=
  ec53021_3397_1_59 ec53021_3397_1_20

theorem ec53021_3397_1_134 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53021_3397_1_81) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec53021_3397_1_81

@[reducible] noncomputable def ec53021_3397_1_135 :
    Nat :=
  ec53021_3397_1_58 ec53021_3397_1_2

@[reducible] noncomputable def ec53021_3397_1_136 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_114

@[reducible] noncomputable def ec53021_3397_1_137 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_131

@[reducible] noncomputable def ec53021_3397_1_138 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_131

@[reducible] noncomputable def ec53021_3397_1_139 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_114

@[reducible] noncomputable def ec53021_3397_1_142 :
    Nat :=
  Nat.mul (nat_lit 20493) ec53021_3397_1_132

@[reducible] noncomputable def ec53021_3397_1_143 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3397_1_109

@[reducible] noncomputable def ec53021_3397_1_145 :
    Nat :=
  ec53021_3397_1_94 ec53021_3397_1_21

@[reducible] noncomputable def ec53021_3397_1_147 :
    Nat :=
  ec53021_3397_1_97 ec53021_3397_1_1

@[reducible] noncomputable def ec53021_3397_1_148 :
    Nat :=
  ec53021_3397_1_103 ec53021_3397_1_11

@[reducible] noncomputable def ec53021_3397_1_149 :
    Nat :=
  ec53021_3397_1_101 ec53021_3397_1_14

@[reducible] noncomputable def ec53021_3397_1_152 :
    Nat :=
  ec53021_3397_1_88 ec53021_3397_1_14

@[reducible] noncomputable def ec53021_3397_1_153 :
    Nat :=
  Nat.mul (nat_lit 3519) ec53021_3397_1_120

@[reducible] noncomputable def ec53021_3397_1_154 :
    Nat :=
  ec53021_3397_1_139 (nat_lit 1)

@[reducible] noncomputable def ec53021_3397_1_157 :
    Nat :=
  ec53021_3397_1_93 ec53021_3397_1_1

@[reducible] noncomputable def ec53021_3397_1_160 :
    Nat :=
  Nat.mul (nat_lit 69) ec53021_3397_1_113

@[reducible] noncomputable def ec53021_3397_1_161 :
    Nat :=
  Nat.mul (nat_lit 3519) ec53021_3397_1_110

@[reducible] noncomputable def ec53021_3397_1_163 :
    Nat :=
  ec53021_3397_1_95 ec53021_3397_1_15

@[reducible] noncomputable def ec53021_3397_1_164 :
    Nat :=
  ec53021_3397_1_89 ec53021_3397_1_15

@[reducible] noncomputable def ec53021_3397_1_165 :
    Nat :=
  ec53021_3397_1_136 (nat_lit 1)

@[reducible] noncomputable def ec53021_3397_1_167 :
    Nat :=
  Nat.mul (nat_lit 3519) ec53021_3397_1_127

@[reducible] noncomputable def ec53021_3397_1_168 :
    Nat :=
  ec53021_3397_1_86 ec53021_3397_1_11

@[reducible] noncomputable def ec53021_3397_1_169 :
    Nat :=
  ec53021_3397_1_138 (nat_lit 1)

@[reducible] noncomputable def ec53021_3397_1_172 :
    Nat :=
  Nat.mul (nat_lit 69) ec53021_3397_1_124

@[reducible] noncomputable def ec53021_3397_1_173 :
    Nat :=
  ec53021_3397_1_105 ec53021_3397_1_21

@[reducible] noncomputable def ec53021_3397_1_175 :
    Nat :=
  ec53021_3397_1_137 (nat_lit 1)

@[reducible] noncomputable def ec53021_3397_1_176 :
    Nat → Nat :=
  Nat.add ec53021_3397_1_153

@[reducible] noncomputable def ec53021_3397_1_177 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec53021_3397_1_130

@[reducible] noncomputable def ec53021_3397_1_180 :
    Nat :=
  ec53021_3397_1_103 ec53021_3397_1_38

@[reducible] noncomputable def ec53021_3397_1_181 :
    Nat :=
  Nat.mul (nat_lit 69) ec53021_3397_1_169

@[reducible] noncomputable def ec53021_3397_1_182 :
    Nat :=
  ec53021_3397_1_86 ec53021_3397_1_38

@[reducible] noncomputable def ec53021_3397_1_183 :
    Nat :=
  Nat.mul (nat_lit 7) ec53021_3397_1_154

@[reducible] noncomputable def ec53021_3397_1_184 :
    Nat :=
  ec53021_3397_1_97 ec53021_3397_1_36

@[reducible] noncomputable def ec53021_3397_1_185 :
    Nat :=
  ec53021_3397_1_136 ec53021_3397_1_9

@[reducible] noncomputable def ec53021_3397_1_187 :
    Nat :=
  ec53021_3397_1_105 ec53021_3397_1_47

@[reducible] noncomputable def ec53021_3397_1_188 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3397_1_152

@[reducible] noncomputable def ec53021_3397_1_189 :
    Nat :=
  ec53021_3397_1_138 ec53021_3397_1_13

@[reducible] noncomputable def ec53021_3397_1_190 :
    Nat :=
  ec53021_3397_1_89 ec53021_3397_1_41

@[reducible] noncomputable def ec53021_3397_1_191 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3397_1_154

@[reducible] noncomputable def ec53021_3397_1_192 :
    Nat :=
  Nat.mul (nat_lit 61479) ec53021_3397_1_169

@[reducible] noncomputable def ec53021_3397_1_193 :
    Nat :=
  ec53021_3397_1_93 ec53021_3397_1_36

@[reducible] noncomputable def ec53021_3397_1_194 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3397_1_164

@[reducible] noncomputable def ec53021_3397_1_195 :
    Nat :=
  ec53021_3397_1_139 ec53021_3397_1_9

@[reducible] noncomputable def ec53021_3397_1_196 :
    Nat :=
  ec53021_3397_1_101 ec53021_3397_1_43

@[reducible] noncomputable def ec53021_3397_1_198 :
    Nat :=
  Nat.mul (nat_lit 263925) ec53021_3397_1_165

@[reducible] noncomputable def ec53021_3397_1_199 :
    Nat :=
  ec53021_3397_1_88 ec53021_3397_1_43

@[reducible] noncomputable def ec53021_3397_1_200 :
    Nat :=
  ec53021_3397_1_137 ec53021_3397_1_13

@[reducible] noncomputable def ec53021_3397_1_201 :
    Nat :=
  Nat.mul (nat_lit 594) ec53021_3397_1_149

@[reducible] noncomputable def ec53021_3397_1_202 :
    Nat :=
  ec53021_3397_1_95 ec53021_3397_1_41

@[reducible] noncomputable def ec53021_3397_1_203 :
    Nat :=
  ec53021_3397_1_94 ec53021_3397_1_47

theorem ec53021_3397_1_204 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_7 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3397_1_7 P) ec53021_3397_1_37)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3397_1_7 P) ec53021_3397_1_37)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_3397_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3397_1_7 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3397_1_7 P) → @LE.le.{0} Real Real.instLE (ec53021_3397_1_7 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3397_1_7 P) ec53021_3397_1_37) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3397_1_48 P ec53021_3397_1_37 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec53021_3397_1_207 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3397_1_7 P) ec53021_3397_1_37)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_3397_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3397_1_7 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3397_1_204 P).2.1

@[reducible] noncomputable def ec53021_3397_1_208 :
    Nat :=
  Nat.mul (nat_lit 300) ec53021_3397_1_187

@[reducible] noncomputable def ec53021_3397_1_209 :
    Nat :=
  ec53021_3397_1_138 ec53021_3397_1_42

@[reducible] noncomputable def ec53021_3397_1_210 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3397_1_199

@[reducible] noncomputable def ec53021_3397_1_212 :
    Nat :=
  Nat.mul (nat_lit 12800) ec53021_3397_1_184

@[reducible] noncomputable def ec53021_3397_1_214 :
    Nat :=
  ec53021_3397_1_137 ec53021_3397_1_42

@[reducible] noncomputable def ec53021_3397_1_215 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3397_1_202

@[reducible] noncomputable def ec53021_3397_1_216 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3397_1_182

@[reducible] noncomputable def ec53021_3397_1_217 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_3397_1_193

@[reducible] noncomputable def ec53021_3397_1_218 :
    Nat :=
  ec53021_3397_1_139 ec53021_3397_1_46

@[reducible] noncomputable def ec53021_3397_1_220 :
    Nat :=
  Nat.add ec53021_3397_1_185 (nat_lit 0)

@[reducible] noncomputable def ec53021_3397_1_221 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3397_1_190

@[reducible] noncomputable def ec53021_3397_1_222 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3397_1_203

@[reducible] noncomputable def ec53021_3397_1_224 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2610577)) ec53021_3397_1_191

@[reducible] noncomputable def ec53021_3397_1_225 :
    Nat :=
  ec53021_3397_1_139 ec53021_3397_1_80

@[reducible] noncomputable def ec53021_3397_1_226 :
    Nat :=
  ec53021_3397_1_137 ec53021_3397_1_71

@[reducible] noncomputable def ec53021_3397_1_227 :
    Nat :=
  ec53021_3397_1_138 ec53021_3397_1_71

@[reducible] noncomputable def ec53021_3397_1_230 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_3397_1_209

@[reducible] noncomputable def ec53021_3397_1_231 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3397_1_214

@[reducible] noncomputable def ec53021_3397_1_232 :
    Nat :=
  Nat.mul (nat_lit 64) ec53021_3397_1_218

@[reducible] noncomputable def ec53021_3397_1_233 :
    Nat :=
  ec53021_3397_1_136 ec53021_3397_1_80

@[reducible] noncomputable def ec53021_3397_1_234 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec53021_3397_1_220

@[reducible] noncomputable def ec53021_3397_1_239 :
    Nat :=
  Nat.mul (nat_lit 10) ec53021_3397_1_233

@[reducible] noncomputable def ec53021_3397_1_241 :
    Nat :=
  Nat.mul (nat_lit 6400) ec53021_3397_1_226

@[reducible] noncomputable def ec53021_3397_1_242 :
    Nat :=
  Nat.mul (nat_lit 64) ec53021_3397_1_225

@[reducible] noncomputable def ec53021_3397_1_243 :
    Nat :=
  Nat.add ec53021_3397_1_121 ec53021_3397_1_135

@[reducible] noncomputable def ec53021_3397_1_273 :
    Nat :=
  Nat.add ec53021_3397_1_160 ec53021_3397_1_188

@[reducible] noncomputable def ec53021_3397_1_275 :
    Nat :=
  Nat.add ec53021_3397_1_180 ec53021_3397_1_168

@[reducible] noncomputable def ec53021_3397_1_277 :
    Nat :=
  Nat.add ec53021_3397_1_202 ec53021_3397_1_164

@[reducible] noncomputable def ec53021_3397_1_278 :
    Nat :=
  ec53021_3397_1_176 ec53021_3397_1_194

@[reducible] noncomputable def ec53021_3397_1_280 :
    Nat :=
  Nat.add ec53021_3397_1_163 ec53021_3397_1_190

@[reducible] noncomputable def ec53021_3397_1_284 :
    Nat :=
  Nat.add ec53021_3397_1_142 ec53021_3397_1_212

@[reducible] noncomputable def ec53021_3397_1_285 :
    Nat :=
  ec53021_3397_1_176 ec53021_3397_1_221

@[reducible] noncomputable def ec53021_3397_1_286 :
    Nat :=
  Nat.add ec53021_3397_1_217 ec53021_3397_1_147

@[reducible] noncomputable def ec53021_3397_1_287 :
    Nat :=
  Nat.add ec53021_3397_1_172 ec53021_3397_1_216

@[reducible] noncomputable def ec53021_3397_1_289 :
    Nat :=
  Nat.add ec53021_3397_1_161 ec53021_3397_1_222

@[reducible] noncomputable def ec53021_3397_1_292 :
    Nat :=
  Nat.add ec53021_3397_1_208 ec53021_3397_1_145

theorem ec53021_3397_1_293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec53021_3397_1_260) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53021_3397_1_260 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

@[reducible] noncomputable def ec53021_3397_1_294 :
    Nat :=
  ec53021_3397_1_19 ec53021_3397_1_280

@[reducible] noncomputable def ec53021_3397_1_295 :
    Nat :=
  ec53021_3397_1_6 ec53021_3397_1_275

@[reducible] noncomputable def ec53021_3397_1_296 :
    Nat :=
  ec53021_3397_1_19 ec53021_3397_1_277

@[reducible] noncomputable def ec53021_3397_1_297 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec53021_3397_1_273

@[reducible] noncomputable def ec53021_3397_1_299 :
    Nat :=
  Nat.add ec53021_3397_1_201 ec53021_3397_1_210

@[reducible] noncomputable def ec53021_3397_1_309 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec53021_3397_1_286

@[reducible] noncomputable def ec53021_3397_1_310 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec53021_3397_1_284

@[reducible] noncomputable def ec53021_3397_1_311 :
    Nat :=
  ec53021_3397_1_19 ec53021_3397_1_292

@[reducible] noncomputable def ec53021_3397_1_312 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec53021_3397_1_289

@[reducible] noncomputable def ec53021_3397_1_316 :
    Nat :=
  Nat.add ec53021_3397_1_181 ec53021_3397_1_231

@[reducible] noncomputable def ec53021_3397_1_320 :
    Nat :=
  Nat.add ec53021_3397_1_198 ec53021_3397_1_232

@[reducible] noncomputable def ec53021_3397_1_326 :
    Nat :=
  ec53021_3397_1_6 ec53021_3397_1_299

@[reducible] noncomputable def ec53021_3397_1_328 :
    Nat :=
  Nat.add ec53021_3397_1_192 ec53021_3397_1_241

@[reducible] noncomputable def ec53021_3397_1_329 :
    Nat :=
  Nat.add ec53021_3397_1_239 ec53021_3397_1_183

@[reducible] noncomputable def ec53021_3397_1_334 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec53021_3397_1_320

@[reducible] noncomputable def ec53021_3397_1_335 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec53021_3397_1_316

@[reducible] noncomputable def ec53021_3397_1_340 :
    Nat :=
  Nat.add ec53021_3397_1_230 ec53021_3397_1_227

@[reducible] noncomputable def ec53021_3397_1_343 :
    Nat :=
  ec53021_3397_1_6 ec53021_3397_1_328

@[reducible] noncomputable def ec53021_3397_1_344 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4095)) ec53021_3397_1_329

theorem ec53021_3397_1_359 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53021_3397_1_84 ec53021_3397_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53021_3397_1_84 ec53021_3397_1_313 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec53021_3397_1_84 ec53021_3397_1_313

theorem ec53021_3397_1_360 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53021_3397_1_84 ec53021_3397_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec53021_3397_1_84 ec53021_3397_1_313) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_84 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec53021_3397_1_84 ec53021_3397_1_313

theorem ec53021_3397_1_362 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53021_3397_1_84 ec53021_3397_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec53021_3397_1_84 ec53021_3397_1_313) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_84 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec53021_3397_1_84 ec53021_3397_1_313

theorem ec53021_3397_1_363 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53021_3397_1_84 ec53021_3397_1_313 ec53021_3397_1_84 ec53021_3397_1_313 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec53021_3397_1_84 ec53021_3397_1_313

theorem ec53021_3397_1_366 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_361 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_361 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_3397_1_361

theorem ec53021_3397_1_367 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_361 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_361 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53021_3397_1_361

theorem ec53021_3397_1_371 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3397_1_361 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3397_1_361 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_3397_1_361

theorem ec53021_3397_1_377 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53021_3397_1_45 ec53021_3397_1_348 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53021_3397_1_45 ec53021_3397_1_348) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_45 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec53021_3397_1_45 ec53021_3397_1_348

theorem ec53021_3397_1_379 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53021_3397_1_45 ec53021_3397_1_348 ec53021_3397_1_45 ec53021_3397_1_348 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec53021_3397_1_45 ec53021_3397_1_348

theorem ec53021_3397_1_381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 (ec53021_3397_1_341 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3397_1_81 (ec53021_3397_1_341 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_81 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_119 (ec53021_3397_1_341 P)

theorem ec53021_3397_1_382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 (ec53021_3397_1_341 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3397_1_81 (ec53021_3397_1_341 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_81 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_115 (ec53021_3397_1_341 P)

theorem ec53021_3397_1_384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 (ec53021_3397_1_341 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 (ec53021_3397_1_341 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_134 (ec53021_3397_1_341 P)

theorem ec53021_3397_1_385 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53021_3397_1_45 ec53021_3397_1_348 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53021_3397_1_45 ec53021_3397_1_348) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_45 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec53021_3397_1_45 ec53021_3397_1_348

theorem ec53021_3397_1_386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 (ec53021_3397_1_341 P) ec53021_3397_1_81 (ec53021_3397_1_341 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_112 (ec53021_3397_1_341 P)

theorem ec53021_3397_1_387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_378 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_378 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3397_1_378 P)

theorem ec53021_3397_1_388 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_383 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_383 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53021_3397_1_383

theorem ec53021_3397_1_389 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_383 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_383 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_3397_1_383

theorem ec53021_3397_1_393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_378 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_378 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3397_1_378 P)

theorem ec53021_3397_1_400 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_3397_1_39 ec53021_3397_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53021_3397_1_39 ec53021_3397_1_368) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_39 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec53021_3397_1_39 ec53021_3397_1_368

theorem ec53021_3397_1_402 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_3397_1_39 ec53021_3397_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53021_3397_1_39 ec53021_3397_1_368) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_39 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec53021_3397_1_39 ec53021_3397_1_368

theorem ec53021_3397_1_405 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_3397_1_39 ec53021_3397_1_368 ec53021_3397_1_39 ec53021_3397_1_368 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec53021_3397_1_39 ec53021_3397_1_368

@[reducible] noncomputable def ec53021_3397_1_407 :
    Nat :=
  Nat.add ec53021_3397_1_340 ec53021_3397_1_200

@[reducible] noncomputable def ec53021_3397_1_413 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_410

@[reducible] noncomputable def ec53021_3397_1_414 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_410

@[reducible] noncomputable def ec53021_3397_1_416 :
    Nat :=
  Nat.add ec53021_3397_1_334 ec53021_3397_1_224

@[reducible] noncomputable def ec53021_3397_1_418 :
    Nat :=
  ec53021_3397_1_413 (nat_lit 1)

@[reducible] noncomputable def ec53021_3397_1_421 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec53021_3397_1_407

@[reducible] noncomputable def ec53021_3397_1_426 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53021_3397_1_418

@[reducible] noncomputable def ec53021_3397_1_432 :
    Nat :=
  Nat.add ec53021_3397_1_278 ec53021_3397_1_294

theorem ec53021_3397_1_433 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3397_1_131 ec53021_3397_1_380 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53021_3397_1_131 ec53021_3397_1_380) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_131 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec53021_3397_1_131 ec53021_3397_1_380

theorem ec53021_3397_1_434 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3397_1_131 ec53021_3397_1_380 ec53021_3397_1_131 ec53021_3397_1_380 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec53021_3397_1_131 ec53021_3397_1_380

@[reducible] noncomputable def ec53021_3397_1_436 :
    Nat :=
  Nat.add ec53021_3397_1_234 ec53021_3397_1_344

theorem ec53021_3397_1_437 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3397_1_131 ec53021_3397_1_380 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3397_1_131 ec53021_3397_1_380 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec53021_3397_1_131 ec53021_3397_1_380

theorem ec53021_3397_1_439 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3397_1_131 ec53021_3397_1_380 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53021_3397_1_131 ec53021_3397_1_380) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_131 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec53021_3397_1_131 ec53021_3397_1_380

theorem ec53021_3397_1_441 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3397_1_438 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3397_1_438 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3397_1_438 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_3397_1_438

theorem ec53021_3397_1_442 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_438 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3397_1_438 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_3397_1_438

theorem ec53021_3397_1_444 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_3397_1_438

theorem ec53021_3397_1_445 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_438 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53021_3397_1_438

theorem ec53021_3397_1_446 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3397_1_438 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3397_1_438 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_3397_1_438

theorem ec53021_3397_1_449 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53021_3397_1_68 ec53021_3397_1_401 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53021_3397_1_68 ec53021_3397_1_401) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_68 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec53021_3397_1_68 ec53021_3397_1_401

theorem ec53021_3397_1_450 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53021_3397_1_68 ec53021_3397_1_401 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53021_3397_1_68 ec53021_3397_1_401) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_68 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec53021_3397_1_68 ec53021_3397_1_401

theorem ec53021_3397_1_453 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53021_3397_1_75 ec53021_3397_1_406 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53021_3397_1_75 ec53021_3397_1_406 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec53021_3397_1_75 ec53021_3397_1_406

theorem ec53021_3397_1_455 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53021_3397_1_68 ec53021_3397_1_401 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53021_3397_1_68 ec53021_3397_1_401 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec53021_3397_1_68 ec53021_3397_1_401

theorem ec53021_3397_1_456 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53021_3397_1_75 ec53021_3397_1_406 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53021_3397_1_75 ec53021_3397_1_406) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_75 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec53021_3397_1_75 ec53021_3397_1_406

theorem ec53021_3397_1_457 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53021_3397_1_68 ec53021_3397_1_401 ec53021_3397_1_68 ec53021_3397_1_401 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec53021_3397_1_68 ec53021_3397_1_401

theorem ec53021_3397_1_458 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53021_3397_1_75 ec53021_3397_1_406 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53021_3397_1_75 ec53021_3397_1_406) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_75 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec53021_3397_1_75 ec53021_3397_1_406

theorem ec53021_3397_1_460 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53021_3397_1_75 ec53021_3397_1_406 ec53021_3397_1_75 ec53021_3397_1_406 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec53021_3397_1_75 ec53021_3397_1_406

theorem ec53021_3397_1_461 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_452 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_452 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53021_3397_1_452

theorem ec53021_3397_1_462 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3397_1_452 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3397_1_452 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_3397_1_452

theorem ec53021_3397_1_463 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_451 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53021_3397_1_451

theorem ec53021_3397_1_464 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_452 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_452 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_3397_1_452

theorem ec53021_3397_1_465 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_3397_1_451

theorem ec53021_3397_1_467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec53021_3397_1_76 (ec53021_3397_1_415 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec53021_3397_1_76 (ec53021_3397_1_415 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_76 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4531024) ec53021_3397_1_76 (ec53021_3397_1_415 P)

theorem ec53021_3397_1_469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec53021_3397_1_76 (ec53021_3397_1_415 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec53021_3397_1_76 (ec53021_3397_1_415 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4531024) ec53021_3397_1_76 (ec53021_3397_1_415 P)

theorem ec53021_3397_1_470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec53021_3397_1_76 (ec53021_3397_1_415 P) ec53021_3397_1_76 (ec53021_3397_1_415 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4531024) ec53021_3397_1_76 (ec53021_3397_1_415 P)

theorem ec53021_3397_1_472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec53021_3397_1_76 (ec53021_3397_1_415 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec53021_3397_1_76 (ec53021_3397_1_415 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_76 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4531024) ec53021_3397_1_76 (ec53021_3397_1_415 P)

theorem ec53021_3397_1_473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_468 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_468 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3397_1_468 P)

theorem ec53021_3397_1_474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_468 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_468 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3397_1_468 P)

theorem ec53021_3397_1_475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_468 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_468 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3397_1_468 P)

theorem ec53021_3397_1_483 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 ec53021_3397_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 ec53021_3397_1_431 d t :=
  ec53021_3397_1_134 ec53021_3397_1_431

theorem ec53021_3397_1_484 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 ec53021_3397_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3397_1_81 ec53021_3397_1_431) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_81 d) :=
  ec53021_3397_1_119 ec53021_3397_1_431

theorem ec53021_3397_1_485 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 ec53021_3397_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3397_1_81 ec53021_3397_1_431) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_81 d) :=
  ec53021_3397_1_115 ec53021_3397_1_431

theorem ec53021_3397_1_487 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 ec53021_3397_1_431 ec53021_3397_1_81 ec53021_3397_1_431 :=
  ec53021_3397_1_112 ec53021_3397_1_431

theorem ec53021_3397_1_488 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_481 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_481 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53021_3397_1_481

theorem ec53021_3397_1_489 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_481 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_481 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_3397_1_481

theorem ec53021_3397_1_493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 (ec53021_3397_1_448 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3397_1_81 (ec53021_3397_1_448 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_81 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_119 (ec53021_3397_1_448 P)

theorem ec53021_3397_1_494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 (ec53021_3397_1_448 P) ec53021_3397_1_81 (ec53021_3397_1_448 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_112 (ec53021_3397_1_448 P)

theorem ec53021_3397_1_495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 (ec53021_3397_1_448 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3397_1_81 (ec53021_3397_1_448 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_81 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_115 (ec53021_3397_1_448 P)

theorem ec53021_3397_1_496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 (ec53021_3397_1_448 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 (ec53021_3397_1_448 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_134 (ec53021_3397_1_448 P)

theorem ec53021_3397_1_500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_497 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_497 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3397_1_497 P)

theorem ec53021_3397_1_502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_497 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_497 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3397_1_497 P)

@[reducible] noncomputable def ec53021_3397_1_503 :
    Nat :=
  ec53021_3397_1_414 ec53021_3397_1_237

theorem ec53021_3397_1_512 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3397_1_57) ec53021_3397_1_169 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3397_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53021_3397_1_57)) (Nat.mul n ec53021_3397_1_169) :=
  ec53021_3397_1_444 ec53021_3397_1_57 ec53021_3397_1_169

@[reducible] noncomputable def ec53021_3397_1_551 :
    Nat :=
  Nat.add ec53021_3397_1_343 ec53021_3397_1_421

theorem ec53021_3397_1_560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec53021_3397_1_114 (ec53021_3397_1_538 P) ec53021_3397_1_114 (ec53021_3397_1_538 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10725960) ec53021_3397_1_114 (ec53021_3397_1_538 P)

theorem ec53021_3397_1_562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec53021_3397_1_114 (ec53021_3397_1_538 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec53021_3397_1_114 (ec53021_3397_1_538 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_114 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10725960) ec53021_3397_1_114 (ec53021_3397_1_538 P)

theorem ec53021_3397_1_563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec53021_3397_1_114 (ec53021_3397_1_538 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec53021_3397_1_114 (ec53021_3397_1_538 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10725960) ec53021_3397_1_114 (ec53021_3397_1_538 P)

theorem ec53021_3397_1_564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec53021_3397_1_114 (ec53021_3397_1_538 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec53021_3397_1_114 (ec53021_3397_1_538 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_114 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10725960) ec53021_3397_1_114 (ec53021_3397_1_538 P)

theorem ec53021_3397_1_566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_561 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_561 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_561 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3397_1_561 P)

theorem ec53021_3397_1_567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_561 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_561 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3397_1_561 P)

theorem ec53021_3397_1_568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_561 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_561 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_561 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3397_1_561 P)

theorem ec53021_3397_1_569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_561 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_561 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3397_1_561 P)

theorem ec53021_3397_1_571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_561 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_561 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3397_1_561 P)

@[reducible] noncomputable def ec53021_3397_1_573 :
    Nat :=
  ec53021_3397_1_413 ec53021_3397_1_396

theorem ec53021_3397_1_579 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53021_3397_1_84 ec53021_3397_1_313 ec53021_3397_1_36 ec53021_3397_1_249 :=
  ec53021_3397_1_359 ec53021_3397_1_36 ec53021_3397_1_28 ec53021_3397_1_249 ec53021_3397_1_363

theorem ec53021_3397_1_587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 (ec53021_3397_1_341 P) ec53021_3397_1_41 (ec53021_3397_1_256 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_384 P ec53021_3397_1_41 (ec53021_3397_1_69 P) (ec53021_3397_1_256 P) (ec53021_3397_1_386 P)

theorem ec53021_3397_1_589 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53021_3397_1_45 ec53021_3397_1_348 ec53021_3397_1_20 ec53021_3397_1_171 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec53021_3397_1_45 ec53021_3397_1_348 ec53021_3397_1_20 ec53021_3397_1_257 ec53021_3397_1_171 ec53021_3397_1_379

@[reducible] noncomputable def ec53021_3397_1_591 :
    Nat :=
  Nat.add ec53021_3397_1_426 ec53021_3397_1_503

theorem ec53021_3397_1_598 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_3397_1_39 ec53021_3397_1_368 ec53021_3397_1_2 ec53021_3397_1_162 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec53021_3397_1_39 ec53021_3397_1_368 ec53021_3397_1_2 ec53021_3397_1_279 ec53021_3397_1_162 ec53021_3397_1_405

theorem ec53021_3397_1_613 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3397_1_131 ec53021_3397_1_380 ec53021_3397_1_71 ec53021_3397_1_315 :=
  ec53021_3397_1_437 ec53021_3397_1_71 ec53021_3397_1_31 ec53021_3397_1_315 ec53021_3397_1_434

theorem ec53021_3397_1_616 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53021_3397_1_68 ec53021_3397_1_401 ec53021_3397_1_38 ec53021_3397_1_248 :=
  ec53021_3397_1_455 ec53021_3397_1_38 ec53021_3397_1_257 ec53021_3397_1_248 ec53021_3397_1_457

theorem ec53021_3397_1_617 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53021_3397_1_75 ec53021_3397_1_406 ec53021_3397_1_43 ec53021_3397_1_347 :=
  ec53021_3397_1_453 ec53021_3397_1_43 ec53021_3397_1_28 ec53021_3397_1_347 ec53021_3397_1_460

theorem ec53021_3397_1_624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec53021_3397_1_76 (ec53021_3397_1_415 P) ec53021_3397_1_47 (ec53021_3397_1_353 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_469 P ec53021_3397_1_47 (ec53021_3397_1_49 P) (ec53021_3397_1_353 P) (ec53021_3397_1_470 P)

theorem ec53021_3397_1_626 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53021_3397_1_84 ec53021_3397_1_313 ec53021_3397_1_1 ec53021_3397_1_156 :=
  ec53021_3397_1_359 ec53021_3397_1_1 ec53021_3397_1_31 ec53021_3397_1_156 ec53021_3397_1_579

theorem ec53021_3397_1_637 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 ec53021_3397_1_431 ec53021_3397_1_41 ec53021_3397_1_252 :=
  ec53021_3397_1_483 ec53021_3397_1_41 ec53021_3397_1_288 ec53021_3397_1_252 ec53021_3397_1_487

theorem ec53021_3397_1_639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 (ec53021_3397_1_341 P) ec53021_3397_1_15 ec53021_3397_1_174 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_384 P ec53021_3397_1_15 (ec53021_3397_1_49 P) ec53021_3397_1_174 (ec53021_3397_1_587 P)

theorem ec53021_3397_1_641 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 (ec53021_3397_1_448 P) ec53021_3397_1_41 ec53021_3397_1_372 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_496 P ec53021_3397_1_41 (ec53021_3397_1_69 P) ec53021_3397_1_372 (ec53021_3397_1_494 P)

theorem ec53021_3397_1_650 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53021_3397_1_68 ec53021_3397_1_401 ec53021_3397_1_11 ec53021_3397_1_140 :=
  ec53021_3397_1_455 ec53021_3397_1_11 ec53021_3397_1_24 ec53021_3397_1_140 ec53021_3397_1_616

theorem ec53021_3397_1_651 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3397_1_131 ec53021_3397_1_380 ec53021_3397_1_42 ec53021_3397_1_253 :=
  ec53021_3397_1_437 ec53021_3397_1_42 ec53021_3397_1_24 ec53021_3397_1_253 ec53021_3397_1_613

theorem ec53021_3397_1_659 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53021_3397_1_75 ec53021_3397_1_406 ec53021_3397_1_14 ec53021_3397_1_146 :=
  ec53021_3397_1_453 ec53021_3397_1_14 ec53021_3397_1_257 ec53021_3397_1_146 ec53021_3397_1_617

theorem ec53021_3397_1_662 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 ec53021_3397_1_431 ec53021_3397_1_15 ec53021_3397_1_174 :=
  ec53021_3397_1_483 ec53021_3397_1_15 ec53021_3397_1_33 ec53021_3397_1_174 ec53021_3397_1_637

theorem ec53021_3397_1_663 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec53021_3397_1_76 (ec53021_3397_1_415 P) ec53021_3397_1_21 ec53021_3397_1_170 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_469 P ec53021_3397_1_21 (ec53021_3397_1_262 P) ec53021_3397_1_170 (ec53021_3397_1_624 P)

theorem ec53021_3397_1_664 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec53021_3397_1_114 (ec53021_3397_1_538 P) ec53021_3397_1_80 (ec53021_3397_1_428 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_563 P ec53021_3397_1_80 ec53021_3397_1_257 (ec53021_3397_1_428 P) (ec53021_3397_1_560 P)

theorem ec53021_3397_1_672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3397_1_81 (ec53021_3397_1_448 P) ec53021_3397_1_15 ec53021_3397_1_174 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_496 P ec53021_3397_1_15 ec53021_3397_1_288 ec53021_3397_1_174 (ec53021_3397_1_641 P)

theorem ec53021_3397_1_674 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3397_1_131 ec53021_3397_1_380 ec53021_3397_1_13 ec53021_3397_1_141 :=
  ec53021_3397_1_437 ec53021_3397_1_13 ec53021_3397_1_33 ec53021_3397_1_141 ec53021_3397_1_651

theorem ec53021_3397_1_693 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53021_3397_1_131 ec53021_3397_1_380) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3397_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3397_1_131 (nat_lit 1)) :=
  ec53021_3397_1_433 (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec53021_3397_1_674

theorem ec53021_3397_1_700 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec53021_3397_1_114 (ec53021_3397_1_538 P) ec53021_3397_1_46 ec53021_3397_1_271 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_563 P ec53021_3397_1_46 (ec53021_3397_1_262 P) ec53021_3397_1_271 (ec53021_3397_1_664 P)

theorem ec53021_3397_1_708 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec53021_3397_1_114 (ec53021_3397_1_538 P) ec53021_3397_1_9 ec53021_3397_1_155 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_563 P ec53021_3397_1_9 ec53021_3397_1_108 ec53021_3397_1_155 (ec53021_3397_1_700 P)

theorem ec53021_3397_1_714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec53021_3397_1_114 (ec53021_3397_1_538 P)) ec53021_3397_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3397_1_114 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_564 P (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec53021_3397_1_708 P)

theorem ec53021_3397_1_745 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3397_1_279 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec53021_3397_1_39 ec53021_3397_1_368 (Nat.add ec53021_3397_1_177 ec53021_3397_1_243) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3397_1_279 (nat_lit 0) (ec53021_3397_1_64 ec53021_3397_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53021_3397_1_404) (ec53021_3397_1_402 ec53021_3397_1_2 ec53021_3397_1_279 ec53021_3397_1_162 ec53021_3397_1_405) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_3397_1_404 ec53021_3397_1_177 ec53021_3397_1_243 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_3397_1_404 ec53021_3397_1_130 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_3397_1_404 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3397_1_57 (nat_lit 0) ec53021_3397_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53021_3397_1_404) (ec53021_3397_1_400 (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53021_3397_1_598) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_3397_1_404 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec53021_3397_1_57) ec53021_3397_1_279 ec53021_3397_1_121 ec53021_3397_1_135 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_3397_1_404 ec53021_3397_1_57 ec53021_3397_1_77 (nat_lit 1000000) (ec53021_3397_1_402 (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53021_3397_1_598)) (ec53021_3397_1_400 ec53021_3397_1_2 ec53021_3397_1_279 ec53021_3397_1_162 ec53021_3397_1_405) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53021_3397_1_279 ec53021_3397_1_57 Bool.false (nat_lit 1000000) (nat_lit 0) ec53021_3397_1_269)))

theorem ec53021_3397_1_748 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53021_3397_1_279) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3397_1_51 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53021_3397_1_279 (ec53021_3397_1_51 P) (ec53021_3397_1_293 P) ec53021_3397_1_745

theorem ec53021_3397_1_749 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3397_1_51 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3397_1_279 (ec53021_3397_1_51 P) ec53021_3397_1_745 (ec53021_3397_1_293 P)

theorem ec53021_3397_1_750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3397_1_7 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3397_1_51 P) (ec53021_3397_1_7 P) (ec53021_3397_1_749 P) (ec53021_3397_1_10 P)

theorem ec53021_3397_1_751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3397_1_51 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3397_1_7 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53021_3397_1_51 P) (ec53021_3397_1_7 P) (ec53021_3397_1_10 P) (ec53021_3397_1_749 P)

theorem ec53021_3397_1_753 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3397_1_7 P) ec53021_3397_1_37) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3397_1_204 P).1 (ec53021_3397_1_750 P)

theorem ec53021_3397_1_772 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3397_1_438 (Nat.add ec53021_3397_1_335 ec53021_3397_1_551) (Bool.or Bool.true Bool.true) :=
  ec53021_3397_1_441 ec53021_3397_1_335 ec53021_3397_1_551 Bool.true Bool.true (ec53021_3397_1_446 ec53021_3397_1_316 Bool.true (nat_lit 38399) (ec53021_3397_1_442 ec53021_3397_1_99 ec53021_3397_1_62 ec53021_3397_1_181 ec53021_3397_1_231 (ec53021_3397_1_512 (nat_lit 69) ec53021_3397_1_693) (ec53021_3397_1_445 ec53021_3397_1_24 ec53021_3397_1_214 (nat_lit 100) (ec53021_3397_1_439 ec53021_3397_1_42 ec53021_3397_1_24 ec53021_3397_1_253 ec53021_3397_1_613)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec53021_3397_1_68 ec53021_3397_1_401 (Nat.add ec53021_3397_1_287 ec53021_3397_1_295) ec53021_3397_1_99 ec53021_3397_1_62 (Nat.mul (nat_lit 69) ec53021_3397_1_122) (Nat.mul (nat_lit 100) ec53021_3397_1_148) (ec53021_3397_1_463 ec53021_3397_1_57 ec53021_3397_1_122 (nat_lit 69) (ec53021_3397_1_449 (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53021_3397_1_650)) (ec53021_3397_1_465 ec53021_3397_1_24 ec53021_3397_1_148 (nat_lit 100) (ec53021_3397_1_450 ec53021_3397_1_11 ec53021_3397_1_24 ec53021_3397_1_140 ec53021_3397_1_616)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_3397_1_451 ec53021_3397_1_287 ec53021_3397_1_295 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_3397_1_451 ec53021_3397_1_99 ec53021_3397_1_268 ec53021_3397_1_172 ec53021_3397_1_216 (ec53021_3397_1_465 ec53021_3397_1_57 ec53021_3397_1_124 (nat_lit 69) (ec53021_3397_1_450 (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53021_3397_1_650)) (ec53021_3397_1_463 ec53021_3397_1_257 ec53021_3397_1_182 (nat_lit 100) (ec53021_3397_1_449 ec53021_3397_1_38 ec53021_3397_1_257 ec53021_3397_1_248 ec53021_3397_1_457)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_3397_1_451 ec53021_3397_1_275 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_3397_1_451 ec53021_3397_1_257 ec53021_3397_1_24 ec53021_3397_1_180 ec53021_3397_1_168 (ec53021_3397_1_450 ec53021_3397_1_38 ec53021_3397_1_257 ec53021_3397_1_248 ec53021_3397_1_457) (ec53021_3397_1_449 ec53021_3397_1_11 ec53021_3397_1_24 ec53021_3397_1_140 ec53021_3397_1_616) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec53021_3397_1_441 ec53021_3397_1_343 ec53021_3397_1_421 Bool.true Bool.false (ec53021_3397_1_446 ec53021_3397_1_328 Bool.true (nat_lit 99) (ec53021_3397_1_442 ec53021_3397_1_107 ec53021_3397_1_60 ec53021_3397_1_192 ec53021_3397_1_241 (ec53021_3397_1_512 (nat_lit 61479) ec53021_3397_1_693) (ec53021_3397_1_445 ec53021_3397_1_31 ec53021_3397_1_226 (nat_lit 6400) (ec53021_3397_1_439 ec53021_3397_1_71 ec53021_3397_1_31 ec53021_3397_1_315 ec53021_3397_1_434)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec53021_3397_1_84 ec53021_3397_1_313 (Nat.add ec53021_3397_1_310 ec53021_3397_1_309) ec53021_3397_1_107 ec53021_3397_1_60 (Nat.mul (nat_lit 61479) ec53021_3397_1_123) (Nat.mul (nat_lit 6400) ec53021_3397_1_157) (ec53021_3397_1_367 ec53021_3397_1_57 ec53021_3397_1_123 (nat_lit 61479) (ec53021_3397_1_362 (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec53021_3397_1_626)) (ec53021_3397_1_366 ec53021_3397_1_31 ec53021_3397_1_157 (nat_lit 6400) (ec53021_3397_1_360 ec53021_3397_1_1 ec53021_3397_1_31 ec53021_3397_1_156 ec53021_3397_1_579)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_3397_1_361 ec53021_3397_1_310 ec53021_3397_1_309 Bool.true Bool.false (ec53021_3397_1_371 ec53021_3397_1_284 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_3397_1_361 ec53021_3397_1_87 ec53021_3397_1_65 ec53021_3397_1_142 ec53021_3397_1_212 (ec53021_3397_1_366 ec53021_3397_1_57 ec53021_3397_1_132 (nat_lit 20493) (ec53021_3397_1_360 (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec53021_3397_1_626)) (ec53021_3397_1_367 ec53021_3397_1_28 ec53021_3397_1_184 (nat_lit 12800) (ec53021_3397_1_362 ec53021_3397_1_36 ec53021_3397_1_28 ec53021_3397_1_249 ec53021_3397_1_363)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec53021_3397_1_75 ec53021_3397_1_406 (Nat.add ec53021_3397_1_297 ec53021_3397_1_326) ec53021_3397_1_87 ec53021_3397_1_65 (Nat.mul (nat_lit 20493) ec53021_3397_1_126) (Nat.mul (nat_lit 12800) ec53021_3397_1_196) (ec53021_3397_1_461 ec53021_3397_1_57 ec53021_3397_1_126 (nat_lit 20493) (ec53021_3397_1_456 (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53021_3397_1_659)) (ec53021_3397_1_464 ec53021_3397_1_28 ec53021_3397_1_196 (nat_lit 12800) (ec53021_3397_1_458 ec53021_3397_1_43 ec53021_3397_1_28 ec53021_3397_1_347 ec53021_3397_1_460)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_3397_1_452 ec53021_3397_1_297 ec53021_3397_1_326 Bool.true Bool.false (ec53021_3397_1_462 ec53021_3397_1_273 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_3397_1_452 ec53021_3397_1_99 ec53021_3397_1_268 ec53021_3397_1_160 ec53021_3397_1_188 (ec53021_3397_1_464 ec53021_3397_1_57 ec53021_3397_1_113 (nat_lit 69) (ec53021_3397_1_458 (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53021_3397_1_659)) (ec53021_3397_1_461 ec53021_3397_1_257 ec53021_3397_1_152 (nat_lit 100) (ec53021_3397_1_456 ec53021_3397_1_14 ec53021_3397_1_257 ec53021_3397_1_146 ec53021_3397_1_617)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec53021_3397_1_462 ec53021_3397_1_299 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53021_3397_1_452 ec53021_3397_1_263 ec53021_3397_1_61 ec53021_3397_1_201 ec53021_3397_1_210 (ec53021_3397_1_464 ec53021_3397_1_257 ec53021_3397_1_149 (nat_lit 594) (ec53021_3397_1_458 ec53021_3397_1_14 ec53021_3397_1_257 ec53021_3397_1_146 ec53021_3397_1_617)) (ec53021_3397_1_461 ec53021_3397_1_28 ec53021_3397_1_199 (nat_lit 256) (ec53021_3397_1_456 ec53021_3397_1_43 ec53021_3397_1_28 ec53021_3397_1_347 ec53021_3397_1_460)) ec53021_3397_1_179)))))) (ec53021_3397_1_371 ec53021_3397_1_286 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_3397_1_361 ec53021_3397_1_66 ec53021_3397_1_31 ec53021_3397_1_217 ec53021_3397_1_147 (ec53021_3397_1_366 ec53021_3397_1_28 ec53021_3397_1_193 (nat_lit 6) (ec53021_3397_1_360 ec53021_3397_1_36 ec53021_3397_1_28 ec53021_3397_1_249 ec53021_3397_1_363)) (ec53021_3397_1_362 ec53021_3397_1_1 ec53021_3397_1_31 ec53021_3397_1_156 ec53021_3397_1_579) ec53021_3397_1_100)))))) (ec53021_3397_1_446 ec53021_3397_1_407 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_3397_1_438 ec53021_3397_1_144 ec53021_3397_1_33 ec53021_3397_1_340 ec53021_3397_1_200 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec53021_3397_1_438 ec53021_3397_1_54 ec53021_3397_1_31 ec53021_3397_1_230 ec53021_3397_1_227 (ec53021_3397_1_444 ec53021_3397_1_24 ec53021_3397_1_209 (nat_lit 6) (ec53021_3397_1_433 ec53021_3397_1_42 ec53021_3397_1_24 ec53021_3397_1_253 ec53021_3397_1_613)) (ec53021_3397_1_433 ec53021_3397_1_71 ec53021_3397_1_31 ec53021_3397_1_315 ec53021_3397_1_434)) (ec53021_3397_1_439 ec53021_3397_1_13 ec53021_3397_1_33 ec53021_3397_1_141 ec53021_3397_1_651) ec53021_3397_1_178)))

theorem ec53021_3397_1_784 :
    @LT.lt.{0} Real Real.instLT ec53021_3397_1_98 ec53021_3397_1_67 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec53021_3397_1_131 ec53021_3397_1_380 (Nat.add ec53021_3397_1_335 ec53021_3397_1_551) ec53021_3397_1_98 ec53021_3397_1_67 (Nat.mul (nat_lit 3519) ec53021_3397_1_175) (Nat.mul (nat_lit 256) ec53021_3397_1_189) (ec53021_3397_1_445 ec53021_3397_1_57 ec53021_3397_1_175 (nat_lit 3519) (ec53021_3397_1_439 (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec53021_3397_1_674)) (ec53021_3397_1_444 ec53021_3397_1_33 ec53021_3397_1_189 (nat_lit 256) (ec53021_3397_1_433 ec53021_3397_1_13 ec53021_3397_1_33 ec53021_3397_1_141 ec53021_3397_1_651)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) ec53021_3397_1_772

theorem ec53021_3397_1_787 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3397_1_481 (Nat.add ec53021_3397_1_153 ec53021_3397_1_194) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_3397_1_481 ec53021_3397_1_98 ec53021_3397_1_67 ec53021_3397_1_153 ec53021_3397_1_194 (ec53021_3397_1_489 ec53021_3397_1_57 ec53021_3397_1_120 (nat_lit 3519) (ec53021_3397_1_485 (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec53021_3397_1_662)) (ec53021_3397_1_488 ec53021_3397_1_33 ec53021_3397_1_164 (nat_lit 256) (ec53021_3397_1_484 ec53021_3397_1_15 ec53021_3397_1_33 ec53021_3397_1_174 ec53021_3397_1_637)) ec53021_3397_1_784

theorem ec53021_3397_1_789 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3397_1_481 ec53021_3397_1_294 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3397_1_481 (Nat.add ec53021_3397_1_278 ec53021_3397_1_294) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_3397_1_481 ec53021_3397_1_278 ec53021_3397_1_294 Bool.true Bool.false ec53021_3397_1_787

theorem ec53021_3397_1_791 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3397_1_481 (Nat.add ec53021_3397_1_278 ec53021_3397_1_294) (Bool.or Bool.true Bool.false) :=
  ec53021_3397_1_789 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_3397_1_481 ec53021_3397_1_280 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_3397_1_481 ec53021_3397_1_33 ec53021_3397_1_288 ec53021_3397_1_163 ec53021_3397_1_190 (ec53021_3397_1_485 ec53021_3397_1_15 ec53021_3397_1_33 ec53021_3397_1_174 ec53021_3397_1_637) (ec53021_3397_1_484 ec53021_3397_1_41 ec53021_3397_1_288 ec53021_3397_1_252 ec53021_3397_1_487) ec53021_3397_1_423))

theorem ec53021_3397_1_795 :
    @LT.lt.{0} Real Real.instLT ec53021_3397_1_98 ec53021_3397_1_304 :=
  ec53021_3397_1_117 ec53021_3397_1_431 ec53021_3397_1_432 ec53021_3397_1_98 ec53021_3397_1_304 ec53021_3397_1_167 ec53021_3397_1_215 (ec53021_3397_1_488 ec53021_3397_1_57 ec53021_3397_1_127 (nat_lit 3519) (ec53021_3397_1_484 (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec53021_3397_1_662)) (ec53021_3397_1_489 ec53021_3397_1_288 ec53021_3397_1_202 (nat_lit 256) (ec53021_3397_1_485 ec53021_3397_1_41 ec53021_3397_1_288 ec53021_3397_1_252 ec53021_3397_1_487)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec53021_3397_1_791

theorem ec53021_3397_1_797 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_497 P) (Nat.add ec53021_3397_1_153 ec53021_3397_1_194) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3397_1_497 P) ec53021_3397_1_98 ec53021_3397_1_304 ec53021_3397_1_153 ec53021_3397_1_194 (ec53021_3397_1_502 P ec53021_3397_1_57 ec53021_3397_1_120 (nat_lit 3519) (ec53021_3397_1_495 P (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53021_3397_1_672 P))) (ec53021_3397_1_500 P ec53021_3397_1_288 ec53021_3397_1_164 (nat_lit 256) (ec53021_3397_1_493 P ec53021_3397_1_15 ec53021_3397_1_288 ec53021_3397_1_174 (ec53021_3397_1_641 P))) ec53021_3397_1_795

theorem ec53021_3397_1_798 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_497 P) ec53021_3397_1_294 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_497 P) (Nat.add ec53021_3397_1_278 ec53021_3397_1_294) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3397_1_497 P) ec53021_3397_1_278 ec53021_3397_1_294 Bool.true Bool.false (ec53021_3397_1_797 P)

theorem ec53021_3397_1_810 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_497 P) (Nat.add ec53021_3397_1_278 ec53021_3397_1_294) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_798 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3397_1_497 P) ec53021_3397_1_280 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_3397_1_497 P) ec53021_3397_1_288 (ec53021_3397_1_69 P) ec53021_3397_1_163 ec53021_3397_1_190 (ec53021_3397_1_495 P ec53021_3397_1_15 ec53021_3397_1_288 ec53021_3397_1_174 (ec53021_3397_1_641 P)) (ec53021_3397_1_493 P ec53021_3397_1_41 (ec53021_3397_1_69 P) ec53021_3397_1_372 (ec53021_3397_1_494 P)) (ec53021_3397_1_748 P)))

theorem ec53021_3397_1_815 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3397_1_98 (ec53021_3397_1_116 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_117 (ec53021_3397_1_448 P) ec53021_3397_1_432 ec53021_3397_1_98 (ec53021_3397_1_116 P) ec53021_3397_1_167 ec53021_3397_1_215 (ec53021_3397_1_500 P ec53021_3397_1_57 ec53021_3397_1_127 (nat_lit 3519) (ec53021_3397_1_493 P (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53021_3397_1_672 P))) (ec53021_3397_1_502 P (ec53021_3397_1_69 P) ec53021_3397_1_202 (nat_lit 256) (ec53021_3397_1_495 P ec53021_3397_1_41 (ec53021_3397_1_69 P) ec53021_3397_1_372 (ec53021_3397_1_494 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec53021_3397_1_810 P)

theorem ec53021_3397_1_817 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_378 P) (Nat.add ec53021_3397_1_153 ec53021_3397_1_221) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3397_1_378 P) ec53021_3397_1_98 (ec53021_3397_1_116 P) ec53021_3397_1_153 ec53021_3397_1_221 (ec53021_3397_1_393 P ec53021_3397_1_57 ec53021_3397_1_120 (nat_lit 3519) (ec53021_3397_1_382 P (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53021_3397_1_639 P))) (ec53021_3397_1_387 P (ec53021_3397_1_69 P) ec53021_3397_1_190 (nat_lit 256) (ec53021_3397_1_381 P ec53021_3397_1_41 (ec53021_3397_1_69 P) (ec53021_3397_1_256 P) (ec53021_3397_1_386 P))) (ec53021_3397_1_815 P)

theorem ec53021_3397_1_818 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_378 P) ec53021_3397_1_296 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_378 P) (Nat.add ec53021_3397_1_285 ec53021_3397_1_296) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3397_1_378 P) ec53021_3397_1_285 ec53021_3397_1_296 Bool.true Bool.false (ec53021_3397_1_817 P)

theorem ec53021_3397_1_824 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_378 P) (Nat.add ec53021_3397_1_285 ec53021_3397_1_296) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_818 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3397_1_378 P) ec53021_3397_1_277 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_3397_1_378 P) (ec53021_3397_1_69 P) (ec53021_3397_1_49 P) ec53021_3397_1_202 ec53021_3397_1_164 (ec53021_3397_1_382 P ec53021_3397_1_41 (ec53021_3397_1_69 P) (ec53021_3397_1_256 P) (ec53021_3397_1_386 P)) (ec53021_3397_1_381 P ec53021_3397_1_15 (ec53021_3397_1_49 P) ec53021_3397_1_174 (ec53021_3397_1_587 P)) (ec53021_3397_1_751 P)))

theorem ec53021_3397_1_827 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3397_1_98 (ec53021_3397_1_70 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_117 (ec53021_3397_1_341 P) (Nat.add ec53021_3397_1_285 ec53021_3397_1_296) ec53021_3397_1_98 (ec53021_3397_1_70 P) ec53021_3397_1_167 (Nat.mul (nat_lit 256) ec53021_3397_1_163) (ec53021_3397_1_387 P ec53021_3397_1_57 ec53021_3397_1_127 (nat_lit 3519) (ec53021_3397_1_381 P (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53021_3397_1_639 P))) (ec53021_3397_1_393 P (ec53021_3397_1_49 P) ec53021_3397_1_163 (nat_lit 256) (ec53021_3397_1_382 P ec53021_3397_1_15 (ec53021_3397_1_49 P) ec53021_3397_1_174 (ec53021_3397_1_587 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec53021_3397_1_824 P)

theorem ec53021_3397_1_831 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_468 P) (Nat.add ec53021_3397_1_161 ec53021_3397_1_222) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3397_1_468 P) ec53021_3397_1_98 (ec53021_3397_1_70 P) ec53021_3397_1_161 ec53021_3397_1_222 (ec53021_3397_1_475 P ec53021_3397_1_57 ec53021_3397_1_110 (nat_lit 3519) (ec53021_3397_1_472 P (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec53021_3397_1_663 P))) (ec53021_3397_1_473 P (ec53021_3397_1_49 P) ec53021_3397_1_203 (nat_lit 256) (ec53021_3397_1_467 P ec53021_3397_1_47 (ec53021_3397_1_49 P) (ec53021_3397_1_353 P) (ec53021_3397_1_470 P))) (ec53021_3397_1_827 P)

theorem ec53021_3397_1_832 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_468 P) (Nat.mul (Nat.succ (nat_lit 299)) ec53021_3397_1_289) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_474 P ec53021_3397_1_289 Bool.true (nat_lit 299) (ec53021_3397_1_831 P)

theorem ec53021_3397_1_833 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_468 P) ec53021_3397_1_311 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_468 P) (Nat.add ec53021_3397_1_312 ec53021_3397_1_311) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3397_1_468 P) ec53021_3397_1_312 ec53021_3397_1_311 Bool.true Bool.false (ec53021_3397_1_832 P)

theorem ec53021_3397_1_837 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_468 P) (Nat.add ec53021_3397_1_312 ec53021_3397_1_311) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_833 P (ec53021_3397_1_474 P ec53021_3397_1_292 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3397_1_468 P) (ec53021_3397_1_73 P) (ec53021_3397_1_262 P) ec53021_3397_1_208 ec53021_3397_1_145 (ec53021_3397_1_475 P (ec53021_3397_1_49 P) ec53021_3397_1_187 (nat_lit 300) (ec53021_3397_1_472 P ec53021_3397_1_47 (ec53021_3397_1_49 P) (ec53021_3397_1_353 P) (ec53021_3397_1_470 P))) (ec53021_3397_1_467 P ec53021_3397_1_21 (ec53021_3397_1_262 P) ec53021_3397_1_170 (ec53021_3397_1_624 P)) (ec53021_3397_1_207 P)))

theorem ec53021_3397_1_841 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3397_1_104 (ec53021_3397_1_272 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4531024) ec53021_3397_1_76 (ec53021_3397_1_415 P) (Nat.add ec53021_3397_1_312 ec53021_3397_1_311) ec53021_3397_1_104 (ec53021_3397_1_272 P) (Nat.mul (nat_lit 263925) ec53021_3397_1_118) (Nat.mul (nat_lit 64) ec53021_3397_1_173) (ec53021_3397_1_473 P ec53021_3397_1_57 ec53021_3397_1_118 (nat_lit 263925) (ec53021_3397_1_467 P (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec53021_3397_1_663 P))) (ec53021_3397_1_475 P (ec53021_3397_1_262 P) ec53021_3397_1_173 (nat_lit 64) (ec53021_3397_1_472 P ec53021_3397_1_21 (ec53021_3397_1_262 P) ec53021_3397_1_170 (ec53021_3397_1_624 P))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) (ec53021_3397_1_837 P)

theorem ec53021_3397_1_847 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_561 P) (Nat.add ec53021_3397_1_198 ec53021_3397_1_232) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_568 P ec53021_3397_1_104 (ec53021_3397_1_272 P) ec53021_3397_1_198 ec53021_3397_1_232 (ec53021_3397_1_571 P ec53021_3397_1_57 ec53021_3397_1_165 (nat_lit 263925) (ec53021_3397_1_562 P (nat_lit 1) ec53021_3397_1_57 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec53021_3397_1_708 P))) (ec53021_3397_1_567 P (ec53021_3397_1_262 P) ec53021_3397_1_218 (nat_lit 64) (ec53021_3397_1_564 P ec53021_3397_1_46 (ec53021_3397_1_262 P) ec53021_3397_1_271 (ec53021_3397_1_664 P))) (ec53021_3397_1_841 P)

theorem ec53021_3397_1_848 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_561 P) (Nat.mul (Nat.succ (nat_lit 9)) ec53021_3397_1_320) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3397_1_569 P ec53021_3397_1_320 Bool.true (nat_lit 9) (ec53021_3397_1_847 P)

end Plan

/-! ## Assembling on common lists -/

section

variable {C : Setup P} {e : ℕ}

-- Box expansion with a common index set.
abbrev Expands (C : Setup P) (u v : ℝ) (n : ℕ) :=
  Shuttle C.W (fun g : Box P.s u => g.val) (fun g : Box P.s v => g.val)
    (C.q * v * exp u) (leakage P u) n

end

/-! ## Invoking the construction at sufficiently large q -/

@[reducible] noncomputable def ec53021_7088_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_7088_1_20 (nat_lit 1)

theorem ec53021_7088_1_38 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec53021_7088_1_20) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec53021_7088_1_20 slots) k Bool.true → @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4) ec53021_7088_1_20 k) Bool.true → False :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4) ec53021_7088_1_20

theorem ec53021_7088_1_41 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec53021_7088_1_20) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec53021_7088_1_20 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec53021_7088_1_20 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_7088_1_20 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4) ec53021_7088_1_20

@[reducible] noncomputable def ec53021_7088_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_7088_1_20 (nat_lit 1)

theorem ec53021_7088_1_46 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec53021_7088_1_20), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec53021_7088_1_20 s ec53021_7088_1_20 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4) ec53021_7088_1_20

theorem ec53021_7088_1_54 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec53021_7088_1_20) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec53021_7088_1_20 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec53021_7088_1_20 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_7088_1_20 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4) ec53021_7088_1_20

@[reducible] noncomputable def ec53021_7088_1_81 :
    Nat :=
  Nat.add ec53021_7088_1_37 (nat_lit 0)

@[reducible] noncomputable def ec53021_7088_1_94 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_7088_1_44

@[reducible] noncomputable def ec53021_7088_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_7088_1_78

@[reducible] noncomputable def ec53021_7088_1_111 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_7088_1_79

@[reducible] noncomputable def ec53021_7088_1_112 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_7088_1_78

@[reducible] noncomputable def ec53021_7088_1_114 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_7088_1_79

theorem ec53021_7088_1_116 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 61548) ec53021_7088_1_78) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 61548) ec53021_7088_1_78 slots) k Bool.true → @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 61548) ec53021_7088_1_78 k) Bool.true → False :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 61548) ec53021_7088_1_78

@[reducible] noncomputable def ec53021_7088_1_117 :
    Nat :=
  ec53021_7088_1_105 (nat_lit 1)

theorem ec53021_7088_1_118 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53021_7088_1_79), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53021_7088_1_79 s ec53021_7088_1_79 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec53021_7088_1_79

@[reducible] noncomputable def ec53021_7088_1_125 :
    Nat :=
  ec53021_7088_1_114 (nat_lit 1)

theorem ec53021_7088_1_129 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 61548) ec53021_7088_1_78) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 61548) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 61548) ec53021_7088_1_78 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 61548) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 61548) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 61548) ec53021_7088_1_78 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_7088_1_78 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 61548) ec53021_7088_1_78

@[reducible] noncomputable def ec53021_7088_1_131 :
    Nat :=
  ec53021_7088_1_112 (nat_lit 1)

theorem ec53021_7088_1_132 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53021_7088_1_79) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53021_7088_1_79 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53021_7088_1_79 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec53021_7088_1_79

theorem ec53021_7088_1_133 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 61548) ec53021_7088_1_78), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 61548) ec53021_7088_1_78 s ec53021_7088_1_78 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 61548) ec53021_7088_1_78

theorem ec53021_7088_1_135 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53021_7088_1_79) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53021_7088_1_79 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53021_7088_1_79 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec53021_7088_1_79 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53021_7088_1_79 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec53021_7088_1_79

theorem ec53021_7088_1_136 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 61548) ec53021_7088_1_78) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 61548) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 61548) ec53021_7088_1_78 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 61548) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 61548) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 61548) ec53021_7088_1_78 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 61548) ec53021_7088_1_78

@[reducible] noncomputable def ec53021_7088_1_154 :
    Nat :=
  ec53021_7088_1_111 (nat_lit 1)

@[reducible] noncomputable def ec53021_7088_1_163 :
    Nat :=
  ec53021_7088_1_111 ec53021_7088_1_15

@[reducible] noncomputable def ec53021_7088_1_168 :
    Nat :=
  Nat.mul (nat_lit 2) ec53021_7088_1_131

@[reducible] noncomputable def ec53021_7088_1_171 :
    Nat :=
  ec53021_7088_1_105 ec53021_7088_1_24

@[reducible] noncomputable def ec53021_7088_1_175 :
    Nat :=
  Nat.mul (nat_lit 2) ec53021_7088_1_125

@[reducible] noncomputable def ec53021_7088_1_184 :
    Nat :=
  ec53021_7088_1_112 ec53021_7088_1_24

@[reducible] noncomputable def ec53021_7088_1_185 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_7088_1_131

@[reducible] noncomputable def ec53021_7088_1_187 :
    Nat :=
  Nat.mul (nat_lit 2) ec53021_7088_1_154

@[reducible] noncomputable def ec53021_7088_1_195 :
    Nat :=
  Nat.mul (nat_lit 2125) ec53021_7088_1_117

@[reducible] noncomputable def ec53021_7088_1_196 :
    Nat :=
  ec53021_7088_1_114 ec53021_7088_1_15

@[reducible] noncomputable def ec53021_7088_1_219 :
    Nat :=
  ec53021_7088_1_114 ec53021_7088_1_59

@[reducible] noncomputable def ec53021_7088_1_223 :
    Nat :=
  ec53021_7088_1_111 ec53021_7088_1_59

@[reducible] noncomputable def ec53021_7088_1_224 :
    Nat :=
  ec53021_7088_1_105 ec53021_7088_1_55

@[reducible] noncomputable def ec53021_7088_1_227 :
    Nat :=
  ec53021_7088_1_112 ec53021_7088_1_55

@[reducible] noncomputable def ec53021_7088_1_228 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 14746)) ec53021_7088_1_185

@[reducible] noncomputable def ec53021_7088_1_232 :
    Nat :=
  Nat.mul (nat_lit 64) ec53021_7088_1_227

@[reducible] noncomputable def ec53021_7088_1_236 :
    Nat :=
  Nat.mul (nat_lit 7) ec53021_7088_1_224

@[reducible] noncomputable def ec53021_7088_1_241 :
    Nat :=
  Nat.add ec53021_7088_1_81 ec53021_7088_1_94

@[reducible] noncomputable def ec53021_7088_1_276 :
    Nat :=
  Nat.add ec53021_7088_1_187 ec53021_7088_1_163

@[reducible] noncomputable def ec53021_7088_1_280 :
    Nat :=
  Nat.add ec53021_7088_1_171 ec53021_7088_1_168

@[reducible] noncomputable def ec53021_7088_1_296 :
    Nat :=
  Nat.add ec53021_7088_1_196 ec53021_7088_1_219

@[reducible] noncomputable def ec53021_7088_1_297 :
    Nat :=
  Nat.add ec53021_7088_1_219 ec53021_7088_1_187

@[reducible] noncomputable def ec53021_7088_1_301 :
    Nat :=
  Nat.add ec53021_7088_1_223 ec53021_7088_1_163

@[reducible] noncomputable def ec53021_7088_1_302 :
    Nat :=
  ec53021_7088_1_22 ec53021_7088_1_280

@[reducible] noncomputable def ec53021_7088_1_305 :
    Nat :=
  Nat.add ec53021_7088_1_236 ec53021_7088_1_184

@[reducible] noncomputable def ec53021_7088_1_308 :
    Nat :=
  Nat.add ec53021_7088_1_195 ec53021_7088_1_232

@[reducible] noncomputable def ec53021_7088_1_324 :
    Nat :=
  ec53021_7088_1_22 ec53021_7088_1_305

@[reducible] noncomputable def ec53021_7088_1_327 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6)) ec53021_7088_1_308

@[reducible] noncomputable def ec53021_7088_1_414 :
    Nat :=
  Nat.add ec53021_7088_1_228 ec53021_7088_1_324

@[reducible] noncomputable def ec53021_7088_1_421 :
    Nat :=
  Nat.add ec53021_7088_1_276 ec53021_7088_1_296

@[reducible] noncomputable def ec53021_7088_1_452 :
    Nat :=
  Nat.add ec53021_7088_1_327 ec53021_7088_1_302

@[reducible] noncomputable def ec53021_7088_1_524 :
    Nat :=
  Nat.add ec53021_7088_1_452 ec53021_7088_1_414

theorem ec53021_7088_1_583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.hS (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

theorem ec53021_7088_1_594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_7088_1_580 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_7088_1_580 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_7088_1_580 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_7088_1_580 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_7088_1_580 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_7088_1_580 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_7088_1_580 P) → @LE.le.{0} Real Real.instLE (ec53021_7088_1_580 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_7088_1_580 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec53021_7088_1_580 P)

theorem ec53021_7088_1_600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv.{0} Real Real.instInv (ec53021_7088_1_596 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_7088_1_596 P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_7088_1_596 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec53021_7088_1_596 P))) (And (@LT.lt.{0} Real Real.instLT (ec53021_7088_1_596 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec53021_7088_1_596 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_7088_1_596 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec53021_7088_1_596 P))) (@LE.le.{0} Real Real.instLE (ec53021_7088_1_596 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec53021_7088_1_596 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec53021_7088_1_596 P)

theorem ec53021_7088_1_603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : Real), @LT.lt.{0} Real Real.instLT (ec53021_7088_1_592 P) y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_7088_1_592 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_7088_1_592 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec53021_7088_1_592 P)

@[reducible] noncomputable def ec53021_7088_1_782 :
    Nat → Nat → Nat :=
  fun (e₁ e₂ : Nat) ↦ ec53021_7088_1_80 e₁ e₂

@[reducible] noncomputable def ec53021_7088_1_789 :
    Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ : Nat) ↦ ec53021_7088_1_80 (ec53021_7088_1_782 e₁ e₂)

@[reducible] noncomputable def ec53021_7088_1_795 :
    Nat → Nat → Nat :=
  fun (e₁ e₂ : Nat) ↦ ec53021_7088_1_782 e₁ e₂

@[reducible] noncomputable def ec53021_7088_1_798 :
    Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ e₃ : Nat) ↦ ec53021_7088_1_789 e₁ e₂ e₃

@[reducible] noncomputable def ec53021_7088_1_813 :
    Nat → Nat → Nat :=
  fun (e₁ e₂ : Nat) ↦ ec53021_7088_1_795 e₁ e₂

@[reducible] noncomputable def ec53021_7088_1_820 :
    Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ q : Nat) ↦ ec53021_7088_1_201 q (ec53021_7088_1_813 e₁ e₂)

@[reducible] noncomputable def ec53021_7088_1_821 :
    Nat → Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ e₃ q : Nat) ↦ ec53021_7088_1_201 q (ec53021_7088_1_798 e₁ e₂ e₃)

@[reducible] noncomputable def ec53021_7088_1_823 :
    Nat → Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ e₃ q : Nat) ↦ ec53021_7088_1_211 (ec53021_7088_1_820 e₁ e₂ q) (ec53021_7088_1_816 e₃ q)

@[reducible] noncomputable def ec53021_7088_1_838 :
    Nat → Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ e₃ q : Nat) ↦ ec53021_7088_1_821 e₁ e₂ e₃ q

@[reducible] noncomputable def ec53021_7088_1_839 :
    Nat → Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ e₃ q : Nat) ↦ ec53021_7088_1_823 e₁ e₂ e₃ q

@[reducible] noncomputable def ec53021_7088_1_853 :
    Nat → Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ e₃ q : Nat) ↦ ec53021_7088_1_839 e₁ e₂ e₃ q

@[reducible] noncomputable def ec53021_7088_1_854 :
    Nat → Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ e₃ q : Nat) ↦ ec53021_7088_1_838 e₁ e₂ e₃ q

@[reducible] noncomputable def ec53021_7088_1_862 :
    Nat → Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ e₃ q : Nat) ↦ ec53021_7088_1_854 e₁ e₂ e₃ q

@[reducible] noncomputable def ec53021_7088_1_864 :
    Nat → Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ e₃ q : Nat) ↦ ec53021_7088_1_853 e₁ e₂ e₃ q

@[reducible] noncomputable def ec53021_7088_1_874 :
    Nat → Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ e₃ q : Nat) ↦ ec53021_7088_1_862 e₁ e₂ e₃ q

@[reducible] noncomputable def ec53021_7088_1_876 :
    Nat → Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ e₃ q : Nat) ↦ ec53021_7088_1_864 e₁ e₂ e₃ q

@[reducible] noncomputable def ec53021_7088_1_883 :
    Nat → Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ e₃ q : Nat) ↦ ec53021_7088_1_876 e₁ e₂ e₃ q

@[reducible] noncomputable def ec53021_7088_1_885 :
    Nat → Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ e₃ q : Nat) ↦ ec53021_7088_1_874 e₁ e₂ e₃ q

@[reducible] noncomputable def ec53021_7088_1_891 :
    Nat → Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ e₃ q : Nat) ↦ ec53021_7088_1_885 e₁ e₂ e₃ q

@[reducible] noncomputable def ec53021_7088_1_892 :
    Nat → Nat → Nat → Nat → Nat :=
  fun (e₁ e₂ e₃ q : Nat) ↦ ec53021_7088_1_883 e₁ e₂ e₃ q

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


