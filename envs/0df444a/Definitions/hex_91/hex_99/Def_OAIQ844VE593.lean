-- Prove2me | Definitions.hex_91.hex_99.Def_OAIQ844VE593
-- name    : OAIQ844VE593
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T08:43:48.034095+00:00
-- url     : https://prove2.me/theorems/9199453e-09cd-523f-918c-b32436b1e3f0
-- title:
--   Definitions bundle OAIQ844VE593 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 215 declarations of OpenAI's Lean: 18 definitions and 197 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_287`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_297`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_299`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_337`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_342`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_392`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_395`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_401`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_403`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_417`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_419`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_550`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_552`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_647`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_656`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_792`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_796`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_835`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_NetworkExistence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/NetworkExistence.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE587`, `OAIQ844VE588` and `OAIQ844VE589` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE595`.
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
import Definitions.hex_f4.hex_d5.Def_OAIQ844VE587
import Definitions.hex_e4.hex_1d.Def_OAIQ844VE588
import Definitions.hex_16.hex_96.Def_OAIQ844VE589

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

@[reducible] noncomputable def ec53021_3195_1_287 :
    Nat :=
  ec53021_3195_1_172 ec53021_3195_1_20

@[reducible] noncomputable def ec53021_3195_1_297 :
    Nat :=
  ec53021_3195_1_180 ec53021_3195_1_15

@[reducible] noncomputable def ec53021_3195_1_299 :
    Nat :=
  ec53021_3195_1_171 ec53021_3195_1_29

@[reducible] noncomputable def ec53021_3195_1_337 :
    Nat :=
  ec53021_3195_1_209 ec53021_3195_1_15

@[reducible] noncomputable def ec53021_3195_1_342 :
    Nat :=
  ec53021_3195_1_203 ec53021_3195_1_29

@[reducible] noncomputable def ec53021_3195_1_392 :
    Nat :=
  ec53021_3195_1_203 ec53021_3195_1_71

@[reducible] noncomputable def ec53021_3195_1_395 :
    Nat :=
  ec53021_3195_1_209 ec53021_3195_1_88

@[reducible] noncomputable def ec53021_3195_1_401 :
    Nat :=
  ec53021_3195_1_171 ec53021_3195_1_71

@[reducible] noncomputable def ec53021_3195_1_403 :
    Nat :=
  Nat.mul (nat_lit 2) ec53021_3195_1_342

@[reducible] noncomputable def ec53021_3195_1_417 :
    Nat :=
  ec53021_3195_1_180 ec53021_3195_1_88

@[reducible] noncomputable def ec53021_3195_1_419 :
    Nat :=
  Nat.mul (nat_lit 2) ec53021_3195_1_297

@[reducible] noncomputable def ec53021_3195_1_550 :
    Nat :=
  Nat.add ec53021_3195_1_211 ec53021_3195_1_337

@[reducible] noncomputable def ec53021_3195_1_552 :
    Nat :=
  Nat.add ec53021_3195_1_231 ec53021_3195_1_299

@[reducible] noncomputable def ec53021_3195_1_647 :
    Nat :=
  Nat.add ec53021_3195_1_401 ec53021_3195_1_403

@[reducible] noncomputable def ec53021_3195_1_656 :
    Nat :=
  Nat.add ec53021_3195_1_419 ec53021_3195_1_395

@[reducible] noncomputable def ec53021_3195_1_792 :
    Nat :=
  Nat.add ec53021_3195_1_552 ec53021_3195_1_392

@[reducible] noncomputable def ec53021_3195_1_796 :
    Nat :=
  Nat.add ec53021_3195_1_417 ec53021_3195_1_550

@[reducible] noncomputable def ec53021_3195_1_835 :
    Nat :=
  ec53021_3195_1_31 ec53021_3195_1_796

theorem ec53021_3195_1_1693 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r) ec53021_3195_1_88 (ec53021_3195_1_1253 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1470 P r ec53021_3195_1_88 (ec53021_3195_1_1232 P r) (ec53021_3195_1_1253 P r) (ec53021_3195_1_1472 P r)

theorem ec53021_3195_1_1696 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r)) (ec53021_3195_1_1232 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_155 ec53021_3195_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1476 P r ec53021_3195_1_88 (ec53021_3195_1_1232 P r) (ec53021_3195_1_1253 P r) (ec53021_3195_1_1472 P r)

theorem ec53021_3195_1_1745 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r) ec53021_3195_1_29 (ec53021_3195_1_1021 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1461 P r ec53021_3195_1_29 (ec53021_3195_1_595 P) (ec53021_3195_1_1021 P r) (ec53021_3195_1_1694 P r)

theorem ec53021_3195_1_1746 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r) ec53021_3195_1_15 (ec53021_3195_1_1014 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1470 P r ec53021_3195_1_15 (ec53021_3195_1_595 P) (ec53021_3195_1_1014 P r) (ec53021_3195_1_1693 P r)

theorem ec53021_3195_1_1747 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_595 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_144 ec53021_3195_1_29) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1462 P r ec53021_3195_1_29 (ec53021_3195_1_595 P) (ec53021_3195_1_1021 P r) (ec53021_3195_1_1694 P r)

theorem ec53021_3195_1_1748 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (ec53021_3195_1_75 P) ec53021_3195_1_1067 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec53021_3195_1_75 P)) (Nat.mul n ec53021_3195_1_1067) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1732 P r (ec53021_3195_1_75 P) ec53021_3195_1_1067

theorem ec53021_3195_1_1810 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_579 P) (ec53021_3195_1_535 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3195_1_946 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8) ec53021_3195_1_100 (ec53021_3195_1_1029 P) (Nat.add ec53021_3195_1_367 ec53021_3195_1_500) (ec53021_3195_1_579 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3195_1_111 (nat_lit 1)) (nat_lit 0) (ec53021_3195_1_1113 P (nat_lit 1) (ec53021_3195_1_579 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec53021_3195_1_1459 P)) (ec53021_3195_1_1116 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1107 P) ec53021_3195_1_367 ec53021_3195_1_500 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_1107 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3195_1_541 P) (nat_lit 0) ec53021_3195_1_222 (ec53021_3195_1_1116 P) (ec53021_3195_1_1113 P ec53021_3195_1_5 (ec53021_3195_1_541 P) (ec53021_3195_1_682 P) (ec53021_3195_1_1112 P)) (ec53021_3195_1_1772 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_3195_1_1107 P) (ec53021_3195_1_579 P) (ec53021_3195_1_548 P) ec53021_3195_1_136 ec53021_3195_1_272 (ec53021_3195_1_1109 P (nat_lit 1) (ec53021_3195_1_579 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec53021_3195_1_1459 P)) (ec53021_3195_1_1109 P ec53021_3195_1_5 (ec53021_3195_1_541 P) (ec53021_3195_1_682 P) (ec53021_3195_1_1112 P)) (ec53021_3195_1_543 P)))) (ec53021_3195_1_1770 P)

theorem ec53021_3195_1_1813 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_579 P) (ec53021_3195_1_535 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_579 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_535 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3195_1_946 P).2.2.2.2.2.2.2.2.2 (ec53021_3195_1_1810 P)

theorem ec53021_3195_1_1863 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT (ec53021_3195_1_566 P) (ec53021_3195_1_1006 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_716 ec53021_3195_1_930) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1685 P r (ec53021_3195_1_566 P) (ec53021_3195_1_1006 P) ec53021_3195_1_716 ec53021_3195_1_930 (ec53021_3195_1_1691 P r (ec53021_3195_1_535 P) ec53021_3195_1_692 (nat_lit 256) (ec53021_3195_1_1678 P r ec53021_3195_1_90 (ec53021_3195_1_535 P) (ec53021_3195_1_846 P) (ec53021_3195_1_1842 P r))) (ec53021_3195_1_1774 P r)

theorem ec53021_3195_1_1874 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910325600) ec53021_3195_1_554 (ec53021_3195_1_1710 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3195_1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_554 ec53021_3195_1_11) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1713 P r ec53021_3195_1_11 ec53021_3195_1_113 (ec53021_3195_1_1413 P r) (ec53021_3195_1_1861 P r)

theorem ec53021_3195_1_1896 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec53021_3195_1_113)) (Nat.mul (nat_lit 18446744073709551616) ec53021_3195_1_629) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1722 P r ec53021_3195_1_113 ec53021_3195_1_629 (nat_lit 18446744073709551616) (ec53021_3195_1_1874 P r)

theorem ec53021_3195_1_1902 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_3195_1_53 ec53021_3195_1_110 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1196 ec53021_3195_1_1158) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1739 P r ec53021_3195_1_110 ec53021_3195_1_53 ec53021_3195_1_1196 ec53021_3195_1_1158 (ec53021_3195_1_1737 P r ec53021_3195_1_56 ec53021_3195_1_1173 (nat_lit 6) (ec53021_3195_1_1730 P r ec53021_3195_1_774 ec53021_3195_1_56 (ec53021_3195_1_1704 P r) (ec53021_3195_1_1786 P r))) (ec53021_3195_1_1728 P r ec53021_3195_1_695 ec53021_3195_1_53 (ec53021_3195_1_1677 P r) (ec53021_3195_1_1818 P r))

theorem ec53021_3195_1_1903 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1196 ec53021_3195_1_1158) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1902 P r ec53021_3195_1_191

theorem ec53021_3195_1_1917 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_75 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_824 ec53021_3195_1_526) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1730 P r ec53021_3195_1_526 (ec53021_3195_1_75 P) (ec53021_3195_1_1525 P r) (ec53021_3195_1_1886 P r)

theorem ec53021_3195_1_1922 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1715 P r) (ec53021_3195_1_1006 P) ec53021_3195_1_886 → @LT.lt.{0} Real Real.instLT ec53021_3195_1_192 (ec53021_3195_1_1006 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_658 ec53021_3195_1_886) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1723 P r ec53021_3195_1_192 (ec53021_3195_1_1006 P) ec53021_3195_1_658 ec53021_3195_1_886 (ec53021_3195_1_1896 P r)

theorem ec53021_3195_1_1932 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.mul (Nat.succ (nat_lit 6399)) ec53021_3195_1_1416) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1741 P r ec53021_3195_1_1416 Bool.false (nat_lit 6399) (ec53021_3195_1_1903 P r)

theorem ec53021_3195_1_1940 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 11) (ec53021_3195_1_75 P)) (Nat.mul (nat_lit 11) ec53021_3195_1_1067) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1748 P r (nat_lit 11) (ec53021_3195_1_1916 P r)

theorem ec53021_3195_1_1941 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec53021_3195_1_75 P))) (Nat.mul (nat_lit 214) ec53021_3195_1_1074) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1737 P r (ec53021_3195_1_75 P) ec53021_3195_1_1074 (nat_lit 214) (ec53021_3195_1_1917 P r)

theorem ec53021_3195_1_1942 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec53021_3195_1_75 P)) (Nat.mul (nat_lit 200) ec53021_3195_1_1067) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1748 P r (nat_lit 200) (ec53021_3195_1_1916 P r)

theorem ec53021_3195_1_1947 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_563 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_824 ec53021_3195_1_498) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1730 P r ec53021_3195_1_498 (ec53021_3195_1_563 P) (ec53021_3195_1_1500 P r) (ec53021_3195_1_1915 P r)

theorem ec53021_3195_1_1949 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) (ec53021_3195_1_563 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_824 ec53021_3195_1_498) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1728 P r ec53021_3195_1_498 (ec53021_3195_1_563 P) (ec53021_3195_1_1500 P r) (ec53021_3195_1_1915 P r)

theorem ec53021_3195_1_1953 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT (ec53021_3195_1_975 P) (ec53021_3195_1_536 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_857 ec53021_3195_1_743) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1685 P r (ec53021_3195_1_975 P) (ec53021_3195_1_536 P) ec53021_3195_1_857 ec53021_3195_1_743 (ec53021_3195_1_1691 P r (ec53021_3195_1_964 P) ec53021_3195_1_818 (nat_lit 2) (ec53021_3195_1_1678 P r ec53021_3195_1_399 (ec53021_3195_1_964 P) (ec53021_3195_1_1495 P r) (ec53021_3195_1_1807 P r))) (ec53021_3195_1_1681 P r ec53021_3195_1_156 (ec53021_3195_1_536 P) (ec53021_3195_1_1146 P) (ec53021_3195_1_1837 P r))

theorem ec53021_3195_1_1959 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) ec53021_3195_1_1523 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1431 ec53021_3195_1_1523) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1736 P r ec53021_3195_1_1431 ec53021_3195_1_1523 Bool.false Bool.false (ec53021_3195_1_1932 P r)

theorem ec53021_3195_1_1961 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (ec53021_3195_1_563 P) ec53021_3195_1_1050 → @Eq.{1} Real (ec53021_3195_1_563 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec53021_3195_1_75 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1099 ec53021_3195_1_1050) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1739 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec53021_3195_1_75 P)) (ec53021_3195_1_563 P) ec53021_3195_1_1099 ec53021_3195_1_1050 (ec53021_3195_1_1941 P r)

theorem ec53021_3195_1_1965 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (ec53021_3195_1_70 P r) ec53021_3195_1_925 → @LE.le.{0} Real Real.instLE (ec53021_3195_1_563 P) (ec53021_3195_1_70 P r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1051 ec53021_3195_1_925) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1734 P r (ec53021_3195_1_563 P) (ec53021_3195_1_70 P r) ec53021_3195_1_1051 ec53021_3195_1_925 (ec53021_3195_1_1947 P r)

theorem ec53021_3195_1_1967 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3195_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_824 ec53021_3195_1_482) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1730 P r ec53021_3195_1_482 ec53021_3195_1_55 (ec53021_3195_1_1481 P r) (ec53021_3195_1_1948 P r)

theorem ec53021_3195_1_1969 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) ec53021_3195_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_824 ec53021_3195_1_482) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1728 P r ec53021_3195_1_482 ec53021_3195_1_55 (ec53021_3195_1_1481 P r) (ec53021_3195_1_1948 P r)

theorem ec53021_3195_1_1976 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT ec53021_3195_1_192 (ec53021_3195_1_1006 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_658 ec53021_3195_1_886) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1922 P r (ec53021_3195_1_1782 P r)

theorem ec53021_3195_1_1979 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_869 ec53021_3195_1_1337) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1906 P (ec53021_3195_1_1796 P)

theorem ec53021_3195_1_1980 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_3195_1_55) (Nat.mul (nat_lit 6) ec53021_3195_1_1031) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1732 P r ec53021_3195_1_55 ec53021_3195_1_1031 (nat_lit 6) (ec53021_3195_1_1969 P r)

theorem ec53021_3195_1_1981 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_3195_1_55)) (Nat.mul (nat_lit 6) ec53021_3195_1_1032) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1737 P r ec53021_3195_1_55 ec53021_3195_1_1032 (nat_lit 6) (ec53021_3195_1_1967 P r)

theorem ec53021_3195_1_1989 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3195_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_824 ec53021_3195_1_385) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1730 P r ec53021_3195_1_385 ec53021_3195_1_57 (ec53021_3195_1_1445 P r) (ec53021_3195_1_1968 P r)

theorem ec53021_3195_1_1997 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_794 ec53021_3195_1_843) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1962 P (ec53021_3195_1_1768 P)

theorem ec53021_3195_1_1998 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.mul (Nat.succ (nat_lit 6399)) ec53021_3195_1_1427) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1632 P ec53021_3195_1_1427 Bool.false (nat_lit 6399) (ec53021_3195_1_1979 P)

theorem ec53021_3195_1_2006 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3195_1_53) ec53021_3195_1_1159 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_3195_1_101 ec53021_3195_1_53)) (Nat.add ec53021_3195_1_1054 ec53021_3195_1_1159) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1740 P r ec53021_3195_1_101 ec53021_3195_1_53 ec53021_3195_1_1054 ec53021_3195_1_1159 (ec53021_3195_1_1981 P r)

theorem ec53021_3195_1_2008 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.mul (Nat.succ (nat_lit 57599)) ec53021_3195_1_1215) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1632 P ec53021_3195_1_1215 Bool.false (nat_lit 57599) (ec53021_3195_1_1997 P)

theorem ec53021_3195_1_2009 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) ec53021_3195_1_101 ec53021_3195_1_1056 → @Eq.{1} Real ec53021_3195_1_57 ec53021_3195_1_101 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_999 ec53021_3195_1_1056) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1735 P r ec53021_3195_1_57 ec53021_3195_1_101 ec53021_3195_1_999 ec53021_3195_1_1056 (ec53021_3195_1_1989 P r)

theorem ec53021_3195_1_2017 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_3195_1_570 P) (ec53021_3195_1_153 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1187 ec53021_3195_1_1085) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1735 P r (ec53021_3195_1_570 P) (ec53021_3195_1_153 P) ec53021_3195_1_1187 ec53021_3195_1_1085 (ec53021_3195_1_1730 P r ec53021_3195_1_802 (ec53021_3195_1_570 P) (ec53021_3195_1_1706 P r) (ec53021_3195_1_1729 P r)) (ec53021_3195_1_1940 P r)

theorem ec53021_3195_1_2018 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1187 ec53021_3195_1_1085) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2017 P r (ec53021_3195_1_450 P)

theorem ec53021_3195_1_2022 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_764 ec53021_3195_1_823) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1992 P (ec53021_3195_1_1768 P)

theorem ec53021_3195_1_2024 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) ec53021_3195_1_1432 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1231 ec53021_3195_1_1432) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1636 P ec53021_3195_1_1231 ec53021_3195_1_1432 Bool.false Bool.false (ec53021_3195_1_2008 P)

theorem ec53021_3195_1_2030 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) ec53021_3195_1_57 ec53021_3195_1_997 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_138 P) ec53021_3195_1_57) (Nat.add ec53021_3195_1_985 ec53021_3195_1_997) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1733 P r (ec53021_3195_1_138 P) ec53021_3195_1_57 ec53021_3195_1_985 ec53021_3195_1_997 (ec53021_3195_1_2010 P r)

theorem ec53021_3195_1_2035 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) (ec53021_3195_1_775 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_824 ec53021_3195_1_246) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1728 P r ec53021_3195_1_246 (ec53021_3195_1_775 P) (ec53021_3195_1_1308 P r) (ec53021_3195_1_2011 P r)

theorem ec53021_3195_1_2040 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.mul (Nat.succ (nat_lit 3199)) ec53021_3195_1_1394) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1741 P r ec53021_3195_1_1394 Bool.false (nat_lit 3199) (ec53021_3195_1_2018 P r)

theorem ec53021_3195_1_2041 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.mul (Nat.succ (nat_lit 70399)) ec53021_3195_1_1177) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1650 P ec53021_3195_1_1177 Bool.false (nat_lit 70399) (ec53021_3195_1_2022 P)

theorem ec53021_3195_1_2043 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_3195_1_657 ec53021_3195_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1138 ec53021_3195_1_1131) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1739 P r ec53021_3195_1_54 ec53021_3195_1_657 ec53021_3195_1_1138 ec53021_3195_1_1131 (ec53021_3195_1_1730 P r ec53021_3195_1_660 ec53021_3195_1_54 (ec53021_3195_1_1671 P r) (ec53021_3195_1_1835 P r)) (ec53021_3195_1_1728 P r ec53021_3195_1_625 ec53021_3195_1_657 (ec53021_3195_1_1620 P r) (ec53021_3195_1_1845 P r))

theorem ec53021_3195_1_2044 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1138 ec53021_3195_1_1131) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2043 P r ec53021_3195_1_1035

theorem ec53021_3195_1_2049 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT (ec53021_3195_1_634 P) (ec53021_3195_1_535 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_684 ec53021_3195_1_701) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1685 P r (ec53021_3195_1_634 P) (ec53021_3195_1_535 P) ec53021_3195_1_684 ec53021_3195_1_701 (ec53021_3195_1_1691 P r (ec53021_3195_1_596 P) ec53021_3195_1_653 (nat_lit 256) (ec53021_3195_1_1688 P r (ec53021_3195_1_579 P) ec53021_3195_1_653 (ec53021_3195_1_1681 P r ec53021_3195_1_38 (ec53021_3195_1_579 P) ec53021_3195_1_371 (ec53021_3195_1_1846 P r)))) (ec53021_3195_1_1681 P r ec53021_3195_1_90 (ec53021_3195_1_535 P) (ec53021_3195_1_846 P) (ec53021_3195_1_1842 P r))

theorem ec53021_3195_1_2050 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_775 P))) ec53021_3195_1_957 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53021_3195_1_1731 P r) (ec53021_3195_1_775 P) ec53021_3195_1_957 (ec53021_3195_1_2035 P r)

theorem ec53021_3195_1_2053 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) (ec53021_3195_1_70 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_824 ec53021_3195_1_154) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1728 P r ec53021_3195_1_154 (ec53021_3195_1_70 P r) (ec53021_3195_1_1243 P) (ec53021_3195_1_2033 P r)

theorem ec53021_3195_1_2055 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) ec53021_3195_1_1411 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1202 ec53021_3195_1_1411) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1649 P ec53021_3195_1_1202 ec53021_3195_1_1411 Bool.false Bool.false (ec53021_3195_1_2041 P)

theorem ec53021_3195_1_2057 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT ec53021_3195_1_192 (ec53021_3195_1_596 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_654 ec53021_3195_1_642) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1685 P r ec53021_3195_1_192 (ec53021_3195_1_596 P) ec53021_3195_1_654 ec53021_3195_1_642 (ec53021_3195_1_1691 P r ec53021_3195_1_113 ec53021_3195_1_613 (nat_lit 18446744073709551616) (ec53021_3195_1_1678 P r (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 241785163922925834954395800)) (ec53021_3195_1_1850 P r))) (ec53021_3195_1_1678 P r ec53021_3195_1_38 (ec53021_3195_1_579 P) ec53021_3195_1_371 (ec53021_3195_1_1846 P r))

theorem ec53021_3195_1_2059 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.mul (Nat.succ (nat_lit 6399)) ec53021_3195_1_1384) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1741 P r ec53021_3195_1_1384 Bool.false (nat_lit 6399) (ec53021_3195_1_2044 P r)

theorem ec53021_3195_1_2067 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3195_1_549) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_824 ec53021_3195_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1730 P r ec53021_3195_1_80 ec53021_3195_1_549 (ec53021_3195_1_1018 P) (ec53021_3195_1_2052 P r)

theorem ec53021_3195_1_2072 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (ec53021_3195_1_812 P) ec53021_3195_1_892 → @Eq.{1} Real (ec53021_3195_1_812 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_775 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_957 ec53021_3195_1_892) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1739 P r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_775 P)) (ec53021_3195_1_812 P) ec53021_3195_1_957 ec53021_3195_1_892 (ec53021_3195_1_2050 P r)

theorem ec53021_3195_1_2073 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_3195_1_560 P) (ec53021_3195_1_133 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1169 ec53021_3195_1_1089) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1735 P r (ec53021_3195_1_560 P) (ec53021_3195_1_133 P) ec53021_3195_1_1169 ec53021_3195_1_1089 (ec53021_3195_1_1730 P r ec53021_3195_1_725 (ec53021_3195_1_560 P) (ec53021_3195_1_1698 P r) (ec53021_3195_1_1803 P r)) (ec53021_3195_1_1942 P r)

theorem ec53021_3195_1_2074 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1169 ec53021_3195_1_1089) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2073 P r (ec53021_3195_1_451 P)

theorem ec53021_3195_1_2079 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) ec53021_3195_1_8 ec53021_3195_1_290 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1727 P r ec53021_3195_1_8 (ec53021_3195_1_812 P) ec53021_3195_1_290 (ec53021_3195_1_2066 P r)

theorem ec53021_3195_1_2080 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) (ec53021_3195_1_812 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_824 ec53021_3195_1_8) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1728 P r ec53021_3195_1_8 (ec53021_3195_1_812 P) ec53021_3195_1_290 (ec53021_3195_1_2066 P r)

theorem ec53021_3195_1_2082 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) ec53021_3195_1_1496 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1391 ec53021_3195_1_1496) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1736 P r ec53021_3195_1_1391 ec53021_3195_1_1496 Bool.false Bool.false (ec53021_3195_1_2059 P r)

theorem ec53021_3195_1_2083 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_3195_1_549)) (Nat.mul (nat_lit 594) ec53021_3195_1_898) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1737 P r ec53021_3195_1_549 ec53021_3195_1_898 (nat_lit 594) (ec53021_3195_1_2067 P r)

theorem ec53021_3195_1_2085 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53021_3195_1_549) (Nat.mul (nat_lit 100) ec53021_3195_1_902) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1749 P r (nat_lit 100) (ec53021_3195_1_2068 P r)

theorem ec53021_3195_1_2086 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) ec53021_3195_1_55 ec53021_3195_1_1031 → @Eq.{1} Real ec53021_3195_1_55 ec53021_3195_1_549 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_898 ec53021_3195_1_1031) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1739 P r ec53021_3195_1_549 ec53021_3195_1_55 ec53021_3195_1_898 ec53021_3195_1_1031 (ec53021_3195_1_2067 P r)

theorem ec53021_3195_1_2087 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1306 ec53021_3195_1_883) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1983 P (ec53021_3195_1_1813 P)

theorem ec53021_3195_1_2090 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.mul (Nat.succ (nat_lit 3199)) ec53021_3195_1_1386) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1741 P r ec53021_3195_1_1386 Bool.false (nat_lit 3199) (ec53021_3195_1_2074 P r)

theorem ec53021_3195_1_2094 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.mul (Nat.succ (nat_lit 6399)) ec53021_3195_1_1405) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1650 P ec53021_3195_1_1405 Bool.false (nat_lit 6399) (ec53021_3195_1_2087 P)

theorem ec53021_3195_1_2095 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3195_1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_824 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1730 P r (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000076)) (ec53021_3195_1_2079 P r)

theorem ec53021_3195_1_2096 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r)) ec53021_3195_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_824 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1728 P r (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000076)) (ec53021_3195_1_2079 P r)

theorem ec53021_3195_1_2098 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) ec53021_3195_1_104 ec53021_3195_1_1190 → @LE.le.{0} Real Real.instLE ec53021_3195_1_583 ec53021_3195_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_932 ec53021_3195_1_1190) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1734 P r ec53021_3195_1_583 ec53021_3195_1_104 ec53021_3195_1_932 ec53021_3195_1_1190 (ec53021_3195_1_2083 P r)

theorem ec53021_3195_1_2102 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) ec53021_3195_1_1409 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1392 ec53021_3195_1_1409) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1736 P r ec53021_3195_1_1392 ec53021_3195_1_1409 Bool.false Bool.false (ec53021_3195_1_2090 P r)

theorem ec53021_3195_1_2103 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53021_3195_1_113)) (Nat.mul (nat_lit 69) ec53021_3195_1_854) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1737 P r ec53021_3195_1_113 ec53021_3195_1_854 (nat_lit 69) (ec53021_3195_1_2095 P r)

theorem ec53021_3195_1_2105 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3195_1_113 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add (nat_lit 0) ec53021_3195_1_842) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1738 P r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3195_1_113 (nat_lit 0) ec53021_3195_1_842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_3195_1_1731 P r)) (ec53021_3195_1_2096 P r)

theorem ec53021_3195_1_2106 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add (nat_lit 0) ec53021_3195_1_842) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2105 P r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec53021_3195_1_2107 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) ec53021_3195_1_591 ec53021_3195_1_933 → @LT.lt.{0} Real Real.instLT ec53021_3195_1_188 ec53021_3195_1_591 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_872 ec53021_3195_1_933) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1738 P r ec53021_3195_1_188 ec53021_3195_1_591 ec53021_3195_1_872 ec53021_3195_1_933 (ec53021_3195_1_2103 P r)

theorem ec53021_3195_1_2112 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_3195_1_101 ec53021_3195_1_53)) (Nat.add ec53021_3195_1_1054 ec53021_3195_1_1159) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2006 P r (ec53021_3195_1_1730 P r ec53021_3195_1_695 ec53021_3195_1_53 (ec53021_3195_1_1677 P r) (ec53021_3195_1_1818 P r))

theorem ec53021_3195_1_2114 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.mul (Nat.succ (nat_lit 72518)) ec53021_3195_1_880) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1741 P r ec53021_3195_1_880 Bool.true (nat_lit 72518) (ec53021_3195_1_2106 P r)

theorem ec53021_3195_1_2126 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) ec53021_3195_1_54 ec53021_3195_1_1140 → @Eq.{1} Real ec53021_3195_1_54 ec53021_3195_1_366 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1368 ec53021_3195_1_1140) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1739 P r ec53021_3195_1_366 ec53021_3195_1_54 ec53021_3195_1_1368 ec53021_3195_1_1140 (ec53021_3195_1_2112 P r)

theorem ec53021_3195_1_2137 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE ec53021_3195_1_583 ec53021_3195_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_932 ec53021_3195_1_1190) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2098 P r (ec53021_3195_1_1732 P r ec53021_3195_1_56 ec53021_3195_1_1175 (nat_lit 256) (ec53021_3195_1_1728 P r ec53021_3195_1_774 ec53021_3195_1_56 (ec53021_3195_1_1704 P r) (ec53021_3195_1_1786 P r)))

theorem ec53021_3195_1_2138 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_932 ec53021_3195_1_1190) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2137 P r ec53021_3195_1_381

theorem ec53021_3195_1_2143 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.mul (Nat.succ (nat_lit 149)) ec53021_3195_1_1362) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1741 P r ec53021_3195_1_1362 Bool.false (nat_lit 149) (ec53021_3195_1_2138 P r)

theorem ec53021_3195_1_2145 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE ec53021_3195_1_657 (ec53021_3195_1_138 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1124 ec53021_3195_1_985) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1734 P r ec53021_3195_1_657 (ec53021_3195_1_138 P) ec53021_3195_1_1124 ec53021_3195_1_985 (ec53021_3195_1_1730 P r ec53021_3195_1_625 ec53021_3195_1_657 (ec53021_3195_1_1620 P r) (ec53021_3195_1_1845 P r)) (ec53021_3195_1_2010 P r)

theorem ec53021_3195_1_2151 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) ec53021_3195_1_1358 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1365 ec53021_3195_1_1358) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1736 P r ec53021_3195_1_1365 ec53021_3195_1_1358 Bool.false Bool.false (ec53021_3195_1_2143 P r)

theorem ec53021_3195_1_2154 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_3195_1_563 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec53021_3195_1_75 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1099 ec53021_3195_1_1050) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1961 P r (ec53021_3195_1_1949 P r)

theorem ec53021_3195_1_2155 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1099 ec53021_3195_1_1050) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2154 P r (ec53021_3195_1_449 P).2.1

theorem ec53021_3195_1_2160 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.mul (Nat.succ (nat_lit 3199)) ec53021_3195_1_1357) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1741 P r ec53021_3195_1_1357 Bool.false (nat_lit 3199) (ec53021_3195_1_2155 P r)

theorem ec53021_3195_1_2177 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_3195_1_54 ec53021_3195_1_366 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1368 ec53021_3195_1_1140) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2126 P r (ec53021_3195_1_1728 P r ec53021_3195_1_660 ec53021_3195_1_54 (ec53021_3195_1_1671 P r) (ec53021_3195_1_1835 P r))

theorem ec53021_3195_1_2178 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1368 ec53021_3195_1_1140) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2177 P r ec53021_3195_1_379

theorem ec53021_3195_1_2180 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_3195_1_57 ec53021_3195_1_101 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_999 ec53021_3195_1_1056) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2009 P r (ec53021_3195_1_1980 P r)

theorem ec53021_3195_1_2181 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_999 ec53021_3195_1_1056) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2180 P r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 64) (nat_lit 6) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true))

theorem ec53021_3195_1_2186 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.mul (Nat.succ (nat_lit 6399)) ec53021_3195_1_1494) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1741 P r ec53021_3195_1_1494 Bool.false (nat_lit 6399) (ec53021_3195_1_2178 P r)

theorem ec53021_3195_1_2187 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.mul (Nat.succ (nat_lit 3199)) ec53021_3195_1_1348) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1741 P r ec53021_3195_1_1348 Bool.false (nat_lit 3199) (ec53021_3195_1_2181 P r)

theorem ec53021_3195_1_2188 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (ec53021_3195_1_563 P) (ec53021_3195_1_70 P r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1051 ec53021_3195_1_925) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1965 P r (ec53021_3195_1_2053 P r)

theorem ec53021_3195_1_2190 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_138 P) ec53021_3195_1_57) (Nat.add ec53021_3195_1_985 ec53021_3195_1_997) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2030 P r (ec53021_3195_1_1991 P r)

theorem ec53021_3195_1_2191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1231 ec53021_3195_1_1432) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2024 P (ec53021_3195_1_1998 P)

theorem ec53021_3195_1_2194 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) ec53021_3195_1_1334 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1350 ec53021_3195_1_1334) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1736 P r ec53021_3195_1_1350 ec53021_3195_1_1334 Bool.false Bool.false (ec53021_3195_1_2187 P r)

theorem ec53021_3195_1_2196 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1051 ec53021_3195_1_925) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2188 P r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53021_3195_1_537 P) (ec53021_3195_1_50 P r) (ec53021_3195_1_14 P r) (ec53021_3195_1_1771 P))

theorem ec53021_3195_1_2200 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real ec53021_3195_1_55 ec53021_3195_1_549 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_898 ec53021_3195_1_1031) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2086 P r (ec53021_3195_1_1969 P r)

theorem ec53021_3195_1_2201 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_898 ec53021_3195_1_1031) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2200 P r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec53021_3195_1_2203 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.mul (Nat.succ (nat_lit 3199)) ec53021_3195_1_1339) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1741 P r ec53021_3195_1_1339 Bool.false (nat_lit 3199) (ec53021_3195_1_2196 P r)

theorem ec53021_3195_1_2209 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.mul (Nat.succ (nat_lit 19199)) ec53021_3195_1_1315) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1741 P r ec53021_3195_1_1315 Bool.false (nat_lit 19199) (ec53021_3195_1_2201 P r)

theorem ec53021_3195_1_2212 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) ec53021_3195_1_908 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1343 ec53021_3195_1_908) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1736 P r ec53021_3195_1_1343 ec53021_3195_1_908 Bool.false Bool.true (ec53021_3195_1_2203 P r)

theorem ec53021_3195_1_2223 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1202 ec53021_3195_1_1411) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2055 P (ec53021_3195_1_2094 P)

theorem ec53021_3195_1_2224 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1392 ec53021_3195_1_1409) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2102 P r (ec53021_3195_1_2040 P r)

theorem ec53021_3195_1_2226 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_3195_1_812 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_775 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_957 ec53021_3195_1_892) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2072 P r (ec53021_3195_1_2080 P r)

theorem ec53021_3195_1_2227 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_957 ec53021_3195_1_892) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2226 P r (ec53021_3195_1_761 P).1

theorem ec53021_3195_1_2229 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.mul (Nat.succ (nat_lit 3199)) ec53021_3195_1_1290) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1741 P r ec53021_3195_1_1290 Bool.false (nat_lit 3199) (ec53021_3195_1_2227 P r)

theorem ec53021_3195_1_2231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) ec53021_3195_1_1556 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1544 ec53021_3195_1_1556) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1736 P r ec53021_3195_1_1544 ec53021_3195_1_1556 Bool.false Bool.false (ec53021_3195_1_2224 P r)

theorem ec53021_3195_1_2233 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) ec53021_3195_1_1509 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1304 ec53021_3195_1_1509) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1736 P r ec53021_3195_1_1304 ec53021_3195_1_1509 Bool.false Bool.false (ec53021_3195_1_2229 P r)

theorem ec53021_3195_1_2234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT ec53021_3195_1_188 ec53021_3195_1_591 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_872 ec53021_3195_1_933) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2107 P r (ec53021_3195_1_2085 P r)

theorem ec53021_3195_1_2235 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_872 ec53021_3195_1_933) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2234 P r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec53021_3195_1_2236 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.mul (Nat.succ (nat_lit 1050)) ec53021_3195_1_1281) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1741 P r ec53021_3195_1_1281 Bool.true (nat_lit 1050) (ec53021_3195_1_2235 P r)

theorem ec53021_3195_1_2238 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) ec53021_3195_1_1360 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1296 ec53021_3195_1_1360) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1736 P r ec53021_3195_1_1296 ec53021_3195_1_1360 Bool.true Bool.false (ec53021_3195_1_2236 P r)

theorem ec53021_3195_1_2248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_3195_1_775 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_138 P) ec53021_3195_1_57) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_951 ec53021_3195_1_1336) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2056 P r (ec53021_3195_1_2190 P r)

theorem ec53021_3195_1_2249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1391 ec53021_3195_1_1496) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2082 P r (ec53021_3195_1_2186 P r)

theorem ec53021_3195_1_2250 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1295 ec53021_3195_1_1510) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1952 P (ec53021_3195_1_2223 P)

theorem ec53021_3195_1_2251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_951 ec53021_3195_1_1336) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2248 P r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec53021_3195_1_738 P) (ec53021_3195_1_91 P) Bool.false (nat_lit 64) (nat_lit 1) (ec53021_3195_1_708 P) (@Eq.refl.{1} Bool Bool.true)).1 (ec53021_3195_1_1766 P))

theorem ec53021_3195_1_2252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.mul (Nat.succ (nat_lit 3199)) ec53021_3195_1_1436) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1741 P r ec53021_3195_1_1436 Bool.false (nat_lit 3199) (ec53021_3195_1_2251 P r)

theorem ec53021_3195_1_2253 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) ec53021_3195_1_1612 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1573 ec53021_3195_1_1612) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1736 P r ec53021_3195_1_1573 ec53021_3195_1_1612 Bool.false Bool.false (ec53021_3195_1_2249 P r)

theorem ec53021_3195_1_2254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1498 ec53021_3195_1_1514) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2101 P (ec53021_3195_1_2191 P)

theorem ec53021_3195_1_2259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1343 ec53021_3195_1_908) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2212 P r (ec53021_3195_1_2114 P r)

theorem ec53021_3195_1_2260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) ec53021_3195_1_1506 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1437 ec53021_3195_1_1506) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1736 P r ec53021_3195_1_1437 ec53021_3195_1_1506 Bool.true Bool.true (ec53021_3195_1_2259 P r)

theorem ec53021_3195_1_2265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1350 ec53021_3195_1_1334) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2194 P r (ec53021_3195_1_2209 P r)

theorem ec53021_3195_1_2276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1296 ec53021_3195_1_1360) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2238 P r (ec53021_3195_1_2160 P r)

theorem ec53021_3195_1_2296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1351 ec53021_3195_1_1443) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2193 P r (ec53021_3195_1_2252 P r)

theorem ec53021_3195_1_2301 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) ec53021_3195_1_1697 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1537 ec53021_3195_1_1697) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1736 P r ec53021_3195_1_1537 ec53021_3195_1_1697 Bool.false Bool.false (ec53021_3195_1_2296 P r)

theorem ec53021_3195_1_2304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1576 ec53021_3195_1_1555) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2232 P (ec53021_3195_1_2250 P)

theorem ec53021_3195_1_2308 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1557 ec53021_3195_1_1628) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2241 P (ec53021_3195_1_2254 P)

theorem ec53021_3195_1_2309 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1304 ec53021_3195_1_1509) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2233 P r (ec53021_3195_1_2265 P r)

theorem ec53021_3195_1_2313 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1437 ec53021_3195_1_1506) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2260 P r (ec53021_3195_1_2276 P r)

theorem ec53021_3195_1_2314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) ec53021_3195_1_1702 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1598 ec53021_3195_1_1702) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1736 P r ec53021_3195_1_1598 ec53021_3195_1_1702 Bool.true Bool.false (ec53021_3195_1_2313 P r)

theorem ec53021_3195_1_2318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1544 ec53021_3195_1_1556) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2231 P r (ec53021_3195_1_2309 P r)

theorem ec53021_3195_1_2343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1598 ec53021_3195_1_1702) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2314 P r (ec53021_3195_1_2318 P r)

theorem ec53021_3195_1_2344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) ec53021_3195_1_1776 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1753 ec53021_3195_1_1776) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1736 P r ec53021_3195_1_1753 ec53021_3195_1_1776 Bool.true Bool.false (ec53021_3195_1_2343 P r)

theorem ec53021_3195_1_2366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r) ec53021_3195_1_141 (ec53021_3195_1_1450 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1466 P r

theorem ec53021_3195_1_2368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r) ec53021_3195_1_144 (ec53021_3195_1_1453 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1475 P r

theorem ec53021_3195_1_2372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r) ec53021_3195_1_29 (ec53021_3195_1_1021 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1745 P r

theorem ec53021_3195_1_2373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1716 P r

theorem ec53021_3195_1_2374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_595 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_144 ec53021_3195_1_29) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1747 P r

theorem ec53021_3195_1_2376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r) ec53021_3195_1_15 (ec53021_3195_1_1014 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1746 P r

theorem ec53021_3195_1_2378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r) ec53021_3195_1_88 (ec53021_3195_1_1253 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1693 P r

theorem ec53021_3195_1_2379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r) ec53021_3195_1_81 (ec53021_3195_1_1259 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1695 P r

theorem ec53021_3195_1_2380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r)) (ec53021_3195_1_1232 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_155 ec53021_3195_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1696 P r

theorem ec53021_3195_1_2384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1684 P r

theorem ec53021_3195_1_2386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r) ec53021_3195_1_213 (ec53021_3195_1_1552 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1759 P r

theorem ec53021_3195_1_2387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1718 P r

theorem ec53021_3195_1_2389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_288 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1603 P r

theorem ec53021_3195_1_2406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_288 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2389 P r

theorem ec53021_3195_1_2410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r) ec53021_3195_1_144 (ec53021_3195_1_1453 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2368 P r

theorem ec53021_3195_1_2411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2384 P r

theorem ec53021_3195_1_2412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r) ec53021_3195_1_29 (ec53021_3195_1_1021 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2372 P r

theorem ec53021_3195_1_2415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r) ec53021_3195_1_213 (ec53021_3195_1_1552 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2386 P r

theorem ec53021_3195_1_2416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_595 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_144 ec53021_3195_1_29) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2374 P r

theorem ec53021_3195_1_2427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r) ec53021_3195_1_15 (ec53021_3195_1_1014 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2376 P r

theorem ec53021_3195_1_2432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2373 P r

theorem ec53021_3195_1_2435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2387 P r

theorem ec53021_3195_1_2436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r) ec53021_3195_1_88 (ec53021_3195_1_1253 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2378 P r

theorem ec53021_3195_1_2437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r) ec53021_3195_1_141 (ec53021_3195_1_1450 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2366 P r

theorem ec53021_3195_1_2439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r) ec53021_3195_1_81 (ec53021_3195_1_1259 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2379 P r

theorem ec53021_3195_1_2442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r)) (ec53021_3195_1_1232 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_155 ec53021_3195_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2380 P r

theorem ec53021_3195_1_2445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), Not (@LE.le.{0} Real Real.instLE (ec53021_3195_1_1389 P r) (ec53021_3195_1_1009 P)) → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_1009 P) (ec53021_3195_1_2367 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (h : Not (@LE.le.{0} Real Real.instLE (ec53021_3195_1_1389 P r) (ec53021_3195_1_1009 P))) ↦ ec53021_3195_1_2402 P r h

theorem ec53021_3611_1_1047 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (ec53021_3611_1_386 P) ec53021_3611_1_683 → @Eq.{1} Real (ec53021_3611_1_386 P) (ec53021_3611_1_365 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_706 ec53021_3611_1_683) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_984 P r C i (ec53021_3611_1_365 P) (ec53021_3611_1_386 P) ec53021_3611_1_706 ec53021_3611_1_683 (ec53021_3611_1_981 P r C i ec53021_3611_1_473 (ec53021_3611_1_365 P) (ec53021_3611_1_963 P r C i) (ec53021_3611_1_1018 P r C i))

theorem ec53021_3611_1_1090 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_479 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 ec53021_3611_1_428) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_981 P r C i ec53021_3611_1_428 (ec53021_3611_1_479 P r) (ec53021_3611_1_959 P r C i) (ec53021_3611_1_1057 P r C i)

theorem ec53021_3611_1_1112 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (ec53021_3611_1_504 P r) ec53021_3611_1_661 → @Eq.{1} Real (ec53021_3611_1_504 P r) (ec53021_3611_1_479 P r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_689 ec53021_3611_1_661) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_984 P r C i (ec53021_3611_1_479 P r) (ec53021_3611_1_504 P r) ec53021_3611_1_689 ec53021_3611_1_661 (ec53021_3611_1_1090 P r C i)

theorem ec53021_3611_1_1126 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (ec53021_3611_1_386 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 ec53021_3611_1_415) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_980 P r C i ec53021_3611_1_415 (ec53021_3611_1_386 P) (ec53021_3611_1_958 P r C i) (ec53021_3611_1_1088 P r C i)

theorem ec53021_3611_1_1158 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_357 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 ec53021_3611_1_408) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_981 P r C i ec53021_3611_1_408 (ec53021_3611_1_357 P) (ec53021_3611_1_957 P r C i) (ec53021_3611_1_1127 P r C i)

theorem ec53021_3611_1_1160 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (ec53021_3611_1_357 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 ec53021_3611_1_408) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_980 P r C i ec53021_3611_1_408 (ec53021_3611_1_357 P) (ec53021_3611_1_957 P r C i) (ec53021_3611_1_1127 P r C i)

theorem ec53021_3611_1_1175 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec53021_3611_1_609 → @Eq.{1} Real (ec53021_3611_1_357 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_677 ec53021_3611_1_609) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_989 P r C i (ec53021_3611_1_357 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec53021_3611_1_677 ec53021_3611_1_609 (ec53021_3611_1_1158 P r C i)

theorem ec53021_3611_1_1179 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_81 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 ec53021_3611_1_395) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_981 P r C i ec53021_3611_1_395 (ec53021_3611_1_81 P r) (ec53021_3611_1_956 P r C i) (ec53021_3611_1_1159 P r C i)

theorem ec53021_3611_1_1193 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (ec53021_3611_1_6 P r) ec53021_3611_1_615 → @Eq.{1} Real (ec53021_3611_1_81 P r) (ec53021_3611_1_6 P r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_673 ec53021_3611_1_615) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_989 P r C i (ec53021_3611_1_81 P r) (ec53021_3611_1_6 P r) ec53021_3611_1_673 ec53021_3611_1_615 (ec53021_3611_1_1179 P r C i)

theorem ec53021_3611_1_1228 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3611_1_386 P) (ec53021_3611_1_365 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_706 ec53021_3611_1_683) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1047 P r C i (ec53021_3611_1_1126 P r C i)

theorem ec53021_3611_1_1229 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_706 ec53021_3611_1_683) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1228 P r C i (ec53021_3611_1_369 P).2

theorem ec53021_3611_1_1236 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_3611_1_822) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_988 P r C i ec53021_3611_1_822 Bool.false (nat_lit 99) (ec53021_3611_1_1229 P r C i)

theorem ec53021_3611_1_1240 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (ec53021_3611_1_504 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 ec53021_3611_1_329) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_980 P r C i ec53021_3611_1_329 (ec53021_3611_1_504 P r) (ec53021_3611_1_925 P r C i) (ec53021_3611_1_1226 P r C i)

theorem ec53021_3611_1_1295 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_385 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 ec53021_3611_1_244) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_981 P r C i ec53021_3611_1_244 (ec53021_3611_1_385 P) (ec53021_3611_1_843 P r) (ec53021_3611_1_1292 P r C i)

theorem ec53021_3611_1_1302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (ec53021_3611_1_357 P) ec53021_3611_1_675 → @Eq.{1} Real (ec53021_3611_1_385 P) (ec53021_3611_1_357 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_635 ec53021_3611_1_675) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_989 P r C i (ec53021_3611_1_385 P) (ec53021_3611_1_357 P) ec53021_3611_1_635 ec53021_3611_1_675 (ec53021_3611_1_1295 P r C i)

theorem ec53021_3611_1_1306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (ec53021_3611_1_6 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 ec53021_3611_1_173) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_980 P r C i ec53021_3611_1_173 (ec53021_3611_1_6 P r) (ec53021_3611_1_781 P) (ec53021_3611_1_1304 P r C i)

theorem ec53021_3611_1_1315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 ec53021_3611_1_155) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_981 P r C i ec53021_3611_1_155 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec53021_3611_1_763 P) (ec53021_3611_1_1308 P r C i)

theorem ec53021_3611_1_1316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3611_1_504 P r) (ec53021_3611_1_479 P r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_689 ec53021_3611_1_661) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1112 P r C i (ec53021_3611_1_1240 P r C i)

theorem ec53021_3611_1_1317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_689 ec53021_3611_1_661) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1316 P r C i (ec53021_3611_1_487 P r).2

theorem ec53021_3611_1_1321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 300) ec53021_3611_1_600) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_985 P r C i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec53021_3611_1_600 (nat_lit 300) (ec53021_3611_1_1315 P r C i)

theorem ec53021_3611_1_1330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_3611_1_806) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_988 P r C i ec53021_3611_1_806 Bool.false (nat_lit 99) (ec53021_3611_1_1317 P r C i)

theorem ec53021_3611_1_1371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3611_1_385 P) (ec53021_3611_1_357 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_635 ec53021_3611_1_675) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1302 P r C i (ec53021_3611_1_1160 P r C i)

theorem ec53021_3611_1_1372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_635 ec53021_3611_1_675) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1371 P r C i (ec53021_3611_1_374 P).2

theorem ec53021_3611_1_1378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_3611_1_785) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_988 P r C i ec53021_3611_1_785 Bool.false (nat_lit 99) (ec53021_3611_1_1372 P r C i)

theorem ec53021_3611_1_1382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) ec53021_3611_1_810 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_791 ec53021_3611_1_810) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_983 P r C i ec53021_3611_1_791 ec53021_3611_1_810 Bool.false Bool.false (ec53021_3611_1_1378 P r C i)

theorem ec53021_3611_1_1386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3611_1_81 P r) (ec53021_3611_1_6 P r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_673 ec53021_3611_1_615) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1193 P r C i (ec53021_3611_1_1306 P r C i)

theorem ec53021_3611_1_1387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_673 ec53021_3611_1_615) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1386 P r C i (ec53021_3611_1_40 P r).2

theorem ec53021_3611_1_1391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3611_1_357 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_677 ec53021_3611_1_609) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1175 P r C i (ec53021_3611_1_1321 P r C i)

theorem ec53021_3611_1_1392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_677 ec53021_3611_1_609) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1391 P r C i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53021_3611_1_357 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 300) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_3611_1_298 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 300) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec53021_3611_1_275 Bool.false (nat_lit 300) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 300)))))

theorem ec53021_3611_1_1393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_3611_1_773) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_988 P r C i ec53021_3611_1_773 Bool.false (nat_lit 99) (ec53021_3611_1_1387 P r C i)

theorem ec53021_3611_1_1395 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_3611_1_777) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_988 P r C i ec53021_3611_1_777 Bool.false (nat_lit 99) (ec53021_3611_1_1392 P r C i)

theorem ec53021_3611_1_1396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) ec53021_3611_1_879 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_779 ec53021_3611_1_879) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_983 P r C i ec53021_3611_1_779 ec53021_3611_1_879 Bool.false Bool.false (ec53021_3611_1_1393 P r C i)

theorem ec53021_3611_1_1399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) ec53021_3611_1_824 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_783 ec53021_3611_1_824) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_983 P r C i ec53021_3611_1_783 ec53021_3611_1_824 Bool.false Bool.false (ec53021_3611_1_1395 P r C i)

theorem ec53021_3611_1_1427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_783 ec53021_3611_1_824) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1399 P r C i (ec53021_3611_1_1236 P r C i)

theorem ec53021_3611_1_1442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_791 ec53021_3611_1_810) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1382 P r C i (ec53021_3611_1_1330 P r C i)

theorem ec53021_3611_1_1455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_779 ec53021_3611_1_879) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1396 P r C i (ec53021_3611_1_1427 P r C i)

theorem ec53021_3611_1_1456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) ec53021_3611_1_921 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_918 ec53021_3611_1_921) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_983 P r C i ec53021_3611_1_918 ec53021_3611_1_921 Bool.false Bool.false (ec53021_3611_1_1455 P r C i)

end Plan

/-! ## Assembling on common lists -/

/-! ## Invoking the construction at sufficiently large q -/

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


