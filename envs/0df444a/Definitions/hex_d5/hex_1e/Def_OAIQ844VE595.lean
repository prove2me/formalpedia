-- Prove2me | Definitions.hex_d5.hex_1e.Def_OAIQ844VE595
-- name    : OAIQ844VE595
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T09:21:49.439723+00:00
-- url     : https://prove2.me/theorems/d51ed6a2-2cb5-505c-a7ae-7f0de17d7656
-- title:
--   Definitions bundle OAIQ844VE595 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 223 declarations of OpenAI's Lean: 6 definitions and 217 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_551`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_785`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_984`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_715`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_755`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3397_1_758`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_NetworkExistence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/NetworkExistence.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE590`, `OAIQ844VE591`, `OAIQ844VE592` and `OAIQ844VE593` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE597`.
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
import Definitions.hex_db.hex_6f.Def_OAIQ844VE590
import Definitions.hex_28.hex_0e.Def_OAIQ844VE591
import Definitions.hex_e7.hex_f4.Def_OAIQ844VE592
import Definitions.hex_91.hex_99.Def_OAIQ844VE593

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_NetworkExistence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

@[reducible] noncomputable def ec53021_3195_1_551 :
    Nat :=
  Nat.add ec53021_3195_1_264 ec53021_3195_1_287

@[reducible] noncomputable def ec53021_3195_1_785 :
    Nat :=
  Nat.add ec53021_3195_1_551 ec53021_3195_1_428

@[reducible] noncomputable def ec53021_3195_1_984 :
    Nat :=
  Nat.add ec53021_3195_1_443 ec53021_3195_1_785

theorem ec53021_3195_1_1971 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_900 ec53021_3195_1_806) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1935 P (ec53021_3195_1_1767 P)

theorem ec53021_3195_1_1978 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.mul (Nat.succ (nat_lit 57599)) ec53021_3195_1_1241) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1632 P ec53021_3195_1_1241 Bool.false (nat_lit 57599) (ec53021_3195_1_1971 P)

theorem ec53021_3195_1_1984 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_1307 ec53021_3195_1_1301) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1591 P ec53021_3195_1_1307 ec53021_3195_1_1301 Bool.false Bool.false (ec53021_3195_1_1595 P ec53021_3195_1_1299 Bool.false (nat_lit 1209599) (ec53021_3195_1_1594 P ec53021_3195_1_657 (ec53021_3195_1_138 P) ec53021_3195_1_986 ec53021_3195_1_873 (ec53021_3195_1_1585 P ec53021_3195_1_587 ec53021_3195_1_657 (ec53021_3195_1_1543 P) (ec53021_3195_1_1587 P)) (ec53021_3195_1_1584 P ec53021_3195_1_473 (ec53021_3195_1_138 P) (ec53021_3195_1_1441 P) (ec53021_3195_1_1793 P)) (ec53021_3195_1_1767 P))) (ec53021_3195_1_1595 P ec53021_3195_1_1287 Bool.false (nat_lit 1209599) (ec53021_3195_1_1594 P (ec53021_3195_1_138 P) (ec53021_3195_1_75 P) ec53021_3195_1_885 ec53021_3195_1_953 (ec53021_3195_1_1585 P ec53021_3195_1_473 (ec53021_3195_1_138 P) (ec53021_3195_1_1441 P) (ec53021_3195_1_1793 P)) (ec53021_3195_1_1777 P) (ec53021_3195_1_1768 P)))

theorem ec53021_3195_1_1996 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) ec53021_3195_1_1340 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1262 ec53021_3195_1_1340) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1636 P ec53021_3195_1_1262 ec53021_3195_1_1340 Bool.false Bool.true (ec53021_3195_1_1978 P)

theorem ec53021_3195_1_2016 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_839 ec53021_3195_1_755) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1977 P (ec53021_3195_1_1767 P)

theorem ec53021_3195_1_2023 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.mul (Nat.succ (nat_lit 70399)) ec53021_3195_1_1191) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1650 P ec53021_3195_1_1191 Bool.false (nat_lit 70399) (ec53021_3195_1_2016 P)

theorem ec53021_3195_1_2042 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) ec53021_3195_1_1342 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1225 ec53021_3195_1_1342) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1649 P ec53021_3195_1_1225 ec53021_3195_1_1342 Bool.false Bool.true (ec53021_3195_1_2023 P)

theorem ec53021_3195_1_2045 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1152 P) (Nat.add ec53021_3195_1_662 ec53021_3195_1_678) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1995 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3195_1_1152 P) ec53021_3195_1_609 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_3195_1_1152 P) ec53021_3195_1_657 (ec53021_3195_1_138 P) ec53021_3195_1_414 ec53021_3195_1_355 (ec53021_3195_1_1144 P ec53021_3195_1_79 ec53021_3195_1_657 (ec53021_3195_1_586 P) (ec53021_3195_1_1149 P)) (ec53021_3195_1_1153 P ec53021_3195_1_43 (ec53021_3195_1_138 P) ec53021_3195_1_333 (ec53021_3195_1_1492 P)) (ec53021_3195_1_1767 P)))

theorem ec53021_3195_1_2062 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3195_1_177 (ec53021_3195_1_275 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_250 (ec53021_3195_1_1069 P) (Nat.add ec53021_3195_1_662 ec53021_3195_1_678) ec53021_3195_1_177 (ec53021_3195_1_275 P) ec53021_3195_1_319 (Nat.mul (nat_lit 256) ec53021_3195_1_328) (ec53021_3195_1_1157 P ec53021_3195_1_113 ec53021_3195_1_271 (nat_lit 3519) (ec53021_3195_1_1153 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53021_3195_1_1548 P))) (ec53021_3195_1_1155 P (ec53021_3195_1_138 P) ec53021_3195_1_328 (nat_lit 256) (ec53021_3195_1_1144 P ec53021_3195_1_43 (ec53021_3195_1_138 P) ec53021_3195_1_333 (ec53021_3195_1_1492 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec53021_3195_1_2045 P)

theorem ec53021_3195_1_2077 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_910 P) (Nat.add ec53021_3195_1_340 ec53021_3195_1_408) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_910 P) ec53021_3195_1_177 (ec53021_3195_1_275 P) ec53021_3195_1_340 ec53021_3195_1_408 (ec53021_3195_1_934 P ec53021_3195_1_113 ec53021_3195_1_220 (nat_lit 3519) (ec53021_3195_1_913 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53021_3195_1_1486 P))) (ec53021_3195_1_940 P (ec53021_3195_1_138 P) ec53021_3195_1_355 (nat_lit 256) (ec53021_3195_1_912 P ec53021_3195_1_43 (ec53021_3195_1_138 P) ec53021_3195_1_333 (ec53021_3195_1_1364 P))) (ec53021_3195_1_2062 P)

theorem ec53021_3195_1_2078 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_910 P) ec53021_3195_1_672 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_910 P) (Nat.add ec53021_3195_1_630 ec53021_3195_1_672) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_910 P) ec53021_3195_1_630 ec53021_3195_1_672 Bool.true Bool.false (ec53021_3195_1_2077 P)

theorem ec53021_3195_1_2104 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_910 P) (Nat.add ec53021_3195_1_630 ec53021_3195_1_672) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2078 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3195_1_910 P) ec53021_3195_1_605 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_3195_1_910 P) (ec53021_3195_1_138 P) (ec53021_3195_1_75 P) ec53021_3195_1_328 ec53021_3195_1_413 (ec53021_3195_1_913 P ec53021_3195_1_43 (ec53021_3195_1_138 P) ec53021_3195_1_333 (ec53021_3195_1_1364 P)) (ec53021_3195_1_912 P ec53021_3195_1_79 (ec53021_3195_1_75 P) (ec53021_3195_1_586 P) (ec53021_3195_1_916 P)) (ec53021_3195_1_1768 P)))

theorem ec53021_3195_1_2108 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3195_1_177 (ec53021_3195_1_148 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_250 (ec53021_3195_1_807 P) ec53021_3195_1_1041 ec53021_3195_1_177 (ec53021_3195_1_148 P) ec53021_3195_1_319 ec53021_3195_1_471 (ec53021_3195_1_940 P ec53021_3195_1_113 ec53021_3195_1_271 (nat_lit 3519) (ec53021_3195_1_912 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53021_3195_1_1486 P))) (ec53021_3195_1_934 P (ec53021_3195_1_75 P) ec53021_3195_1_414 (nat_lit 256) (ec53021_3195_1_913 P ec53021_3195_1_79 (ec53021_3195_1_75 P) (ec53021_3195_1_586 P) (ec53021_3195_1_916 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec53021_3195_1_2104 P)

theorem ec53021_3195_1_2115 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1097 P) (Nat.add ec53021_3195_1_332 ec53021_3195_1_461) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_1097 P) ec53021_3195_1_177 (ec53021_3195_1_148 P) ec53021_3195_1_332 ec53021_3195_1_461 (ec53021_3195_1_1115 P ec53021_3195_1_113 ec53021_3195_1_235 (nat_lit 3519) (ec53021_3195_1_1095 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 167124)) (ec53021_3195_1_1536 P))) (ec53021_3195_1_1110 P (ec53021_3195_1_75 P) ec53021_3195_1_383 (nat_lit 256) (ec53021_3195_1_1102 P ec53021_3195_1_83 (ec53021_3195_1_75 P) (ec53021_3195_1_836 P) (ec53021_3195_1_1093 P))) (ec53021_3195_1_2108 P)

theorem ec53021_3195_1_2116 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1091 P) (Nat.add ec53021_3195_1_339 ec53021_3195_1_468) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_1091 P) ec53021_3195_1_177 (ec53021_3195_1_148 P) ec53021_3195_1_339 ec53021_3195_1_468 (ec53021_3195_1_1105 P ec53021_3195_1_113 ec53021_3195_1_225 (nat_lit 3519) (ec53021_3195_1_1092 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3021024)) (ec53021_3195_1_1535 P))) (ec53021_3195_1_1114 P (ec53021_3195_1_75 P) ec53021_3195_1_439 (nat_lit 256) (ec53021_3195_1_1087 P ec53021_3195_1_73 (ec53021_3195_1_75 P) (ec53021_3195_1_834 P) (ec53021_3195_1_1094 P))) (ec53021_3195_1_2108 P)

theorem ec53021_3195_1_2118 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1091 P) (Nat.mul (Nat.succ (nat_lit 199)) ec53021_3195_1_649) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1111 P ec53021_3195_1_649 Bool.true (nat_lit 199) (ec53021_3195_1_2116 P)

theorem ec53021_3195_1_2119 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1097 P) (Nat.mul (Nat.succ (nat_lit 10)) ec53021_3195_1_659) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1106 P ec53021_3195_1_659 Bool.true (nat_lit 10) (ec53021_3195_1_2115 P)

theorem ec53021_3195_1_2121 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1097 P) ec53021_3195_1_713 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1097 P) (Nat.add ec53021_3195_1_706 ec53021_3195_1_713) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1097 P) ec53021_3195_1_706 ec53021_3195_1_713 Bool.true Bool.false (ec53021_3195_1_2119 P)

theorem ec53021_3195_1_2122 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1091 P) ec53021_3195_1_714 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1091 P) (Nat.add ec53021_3195_1_709 ec53021_3195_1_714) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1091 P) ec53021_3195_1_709 ec53021_3195_1_714 Bool.true Bool.false (ec53021_3195_1_2118 P)

theorem ec53021_3195_1_2128 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1091 P) (Nat.add ec53021_3195_1_709 ec53021_3195_1_714) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2122 P (ec53021_3195_1_1111 P ec53021_3195_1_661 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3195_1_1091 P) (ec53021_3195_1_133 P) (ec53021_3195_1_560 P) ec53021_3195_1_480 ec53021_3195_1_314 (ec53021_3195_1_1105 P (ec53021_3195_1_75 P) ec53021_3195_1_445 (nat_lit 200) (ec53021_3195_1_1092 P ec53021_3195_1_73 (ec53021_3195_1_75 P) (ec53021_3195_1_834 P) (ec53021_3195_1_1094 P))) (ec53021_3195_1_1087 P ec53021_3195_1_39 (ec53021_3195_1_560 P) ec53021_3195_1_361 (ec53021_3195_1_1452 P)) (ec53021_3195_1_451 P)))

theorem ec53021_3195_1_2129 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1097 P) (Nat.add ec53021_3195_1_706 ec53021_3195_1_713) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2121 P (ec53021_3195_1_1106 P ec53021_3195_1_644 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3195_1_1097 P) (ec53021_3195_1_153 P) (ec53021_3195_1_570 P) ec53021_3195_1_463 ec53021_3195_1_306 (ec53021_3195_1_1115 P (ec53021_3195_1_75 P) ec53021_3195_1_398 (nat_lit 11) (ec53021_3195_1_1095 P ec53021_3195_1_83 (ec53021_3195_1_75 P) (ec53021_3195_1_836 P) (ec53021_3195_1_1093 P))) (ec53021_3195_1_1102 P ec53021_3195_1_48 (ec53021_3195_1_570 P) ec53021_3195_1_354 (ec53021_3195_1_1454 P)) (ec53021_3195_1_450 P)))

theorem ec53021_3195_1_2132 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3195_1_186 (ec53021_3195_1_602 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3021024) ec53021_3195_1_151 (ec53021_3195_1_992 P) (Nat.add ec53021_3195_1_709 ec53021_3195_1_714) ec53021_3195_1_186 (ec53021_3195_1_602 P) (Nat.mul (nat_lit 87975) ec53021_3195_1_227) (Nat.mul (nat_lit 32) ec53021_3195_1_370) (ec53021_3195_1_1114 P ec53021_3195_1_113 ec53021_3195_1_227 (nat_lit 87975) (ec53021_3195_1_1087 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3021024)) (ec53021_3195_1_1535 P))) (ec53021_3195_1_1105 P (ec53021_3195_1_560 P) ec53021_3195_1_370 (nat_lit 32) (ec53021_3195_1_1092 P ec53021_3195_1_39 (ec53021_3195_1_560 P) ec53021_3195_1_361 (ec53021_3195_1_1452 P))) (nat_lit 7) (@Eq.refl.{1} Bool Bool.true) (ec53021_3195_1_2128 P)

theorem ec53021_3195_1_2133 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3195_1_193 (ec53021_3195_1_600 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 167124) ec53021_3195_1_129 (ec53021_3195_1_995 P) (Nat.add ec53021_3195_1_706 ec53021_3195_1_713) ec53021_3195_1_193 (ec53021_3195_1_600 P) (Nat.mul (nat_lit 38709) ec53021_3195_1_233) (Nat.mul (nat_lit 256) ec53021_3195_1_321) (ec53021_3195_1_1110 P ec53021_3195_1_113 ec53021_3195_1_233 (nat_lit 38709) (ec53021_3195_1_1102 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 167124)) (ec53021_3195_1_1536 P))) (ec53021_3195_1_1115 P (ec53021_3195_1_570 P) ec53021_3195_1_321 (nat_lit 256) (ec53021_3195_1_1095 P ec53021_3195_1_48 (ec53021_3195_1_570 P) ec53021_3195_1_354 (ec53021_3195_1_1454 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec53021_3195_1_2129 P)

theorem ec53021_3195_1_2140 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1204 P) (Nat.add ec53021_3195_1_310 ec53021_3195_1_484) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1218 P ec53021_3195_1_193 (ec53021_3195_1_600 P) ec53021_3195_1_310 ec53021_3195_1_484 (ec53021_3195_1_1219 P ec53021_3195_1_113 ec53021_3195_1_274 (nat_lit 38709) (ec53021_3195_1_1201 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10214441984)) (ec53021_3195_1_1567 P))) (ec53021_3195_1_1210 P (ec53021_3195_1_570 P) ec53021_3195_1_405 (nat_lit 256) (ec53021_3195_1_1200 P ec53021_3195_1_67 (ec53021_3195_1_570 P) (ec53021_3195_1_814 P) (ec53021_3195_1_1206 P))) (ec53021_3195_1_2133 P)

theorem ec53021_3195_1_2142 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1235 P) (Nat.add ec53021_3195_1_307 ec53021_3195_1_472) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_1235 P) ec53021_3195_1_193 (ec53021_3195_1_600 P) ec53021_3195_1_307 ec53021_3195_1_472 (ec53021_3195_1_1244 P ec53021_3195_1_113 ec53021_3195_1_236 (nat_lit 38709) (ec53021_3195_1_1237 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 156884)) (ec53021_3195_1_1581 P))) (ec53021_3195_1_1242 P (ec53021_3195_1_570 P) ec53021_3195_1_422 (nat_lit 256) (ec53021_3195_1_1236 P ec53021_3195_1_87 (ec53021_3195_1_570 P) (ec53021_3195_1_875 P) (ec53021_3195_1_1239 P))) (ec53021_3195_1_2133 P)

theorem ec53021_3195_1_2144 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1204 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec53021_3195_1_648) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1216 P ec53021_3195_1_648 Bool.true (nat_lit 65535) (ec53021_3195_1_2140 P)

theorem ec53021_3195_1_2147 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1235 P) ec53021_3195_1_674 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1235 P) (Nat.add ec53021_3195_1_668 ec53021_3195_1_674) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1235 P) ec53021_3195_1_668 ec53021_3195_1_674 Bool.true Bool.false (ec53021_3195_1_2142 P)

theorem ec53021_3195_1_2148 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_1246 ec53021_3195_1_1489) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1878 P (ec53021_3195_1_1984 P)

theorem ec53021_3195_1_2149 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1204 P) ec53021_3195_1_896 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1204 P) (Nat.add ec53021_3195_1_705 ec53021_3195_1_896) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1204 P) ec53021_3195_1_705 ec53021_3195_1_896 Bool.true Bool.true (ec53021_3195_1_2144 P)

theorem ec53021_3195_1_2150 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1421 P) (Nat.add ec53021_3195_1_421 ec53021_3195_1_527) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1425 P ec53021_3195_1_186 (ec53021_3195_1_602 P) ec53021_3195_1_421 ec53021_3195_1_527 (ec53021_3195_1_1448 P (nat_lit 87975) (ec53021_3195_1_1756 P)) (ec53021_3195_1_1430 P (ec53021_3195_1_560 P) ec53021_3195_1_506 (nat_lit 32) (ec53021_3195_1_1417 P ec53021_3195_1_158 (ec53021_3195_1_560 P) (ec53021_3195_1_1333 P) (ec53021_3195_1_1420 P))) (ec53021_3195_1_2132 P)

theorem ec53021_3195_1_2152 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1235 P) (Nat.add ec53021_3195_1_668 ec53021_3195_1_674) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2147 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3195_1_1235 P) ec53021_3195_1_616 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3195_1_1235 P) (ec53021_3195_1_570 P) (ec53021_3195_1_628 P) ec53021_3195_1_406 ec53021_3195_1_302 (ec53021_3195_1_1237 P ec53021_3195_1_87 (ec53021_3195_1_570 P) (ec53021_3195_1_875 P) (ec53021_3195_1_1239 P)) (ec53021_3195_1_1236 P ec53021_3195_1_32 (ec53021_3195_1_628 P) ec53021_3195_1_357 (ec53021_3195_1_1515 P)) (ec53021_3195_1_562 P)))

theorem ec53021_3195_1_2153 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1421 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_3195_1_770) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1424 P ec53021_3195_1_770 Bool.true (nat_lit 255) (ec53021_3195_1_2150 P)

theorem ec53021_3195_1_2157 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1421 P) ec53021_3195_1_994 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1421 P) (Nat.add ec53021_3195_1_810 ec53021_3195_1_994) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1426 P ec53021_3195_1_810 ec53021_3195_1_994 Bool.true Bool.false (ec53021_3195_1_2153 P)

theorem ec53021_3195_1_2158 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1124 ec53021_3195_1_985) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2145 P r (ec53021_3195_1_1767 P)

theorem ec53021_3195_1_2161 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3195_1_193 (ec53021_3195_1_664 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 156884) ec53021_3195_1_126 (ec53021_3195_1_1171 P) (Nat.add ec53021_3195_1_668 ec53021_3195_1_674) ec53021_3195_1_193 (ec53021_3195_1_664 P) (Nat.mul (nat_lit 38709) ec53021_3195_1_240) (Nat.mul (nat_lit 256) ec53021_3195_1_348) (ec53021_3195_1_1242 P ec53021_3195_1_113 ec53021_3195_1_240 (nat_lit 38709) (ec53021_3195_1_1236 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 156884)) (ec53021_3195_1_1581 P))) (ec53021_3195_1_1244 P (ec53021_3195_1_628 P) ec53021_3195_1_348 (nat_lit 256) (ec53021_3195_1_1237 P ec53021_3195_1_32 (ec53021_3195_1_628 P) ec53021_3195_1_357 (ec53021_3195_1_1515 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec53021_3195_1_2152 P)

theorem ec53021_3195_1_2162 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.mul (Nat.succ (nat_lit 6399)) ec53021_3195_1_1352) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1741 P r ec53021_3195_1_1352 Bool.false (nat_lit 6399) (ec53021_3195_1_2158 P r)

theorem ec53021_3195_1_2163 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1204 P) (Nat.add ec53021_3195_1_705 ec53021_3195_1_896) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2149 P (ec53021_3195_1_1216 P ec53021_3195_1_861 Bool.true (nat_lit 255) (ec53021_3195_1_1218 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53021_3195_1_570 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_541 P) ec53021_3195_1_198) ec53021_3195_1_460 ec53021_3195_1_588 (ec53021_3195_1_1219 P (ec53021_3195_1_570 P) ec53021_3195_1_435 (nat_lit 65536) (ec53021_3195_1_1201 P ec53021_3195_1_67 (ec53021_3195_1_570 P) (ec53021_3195_1_814 P) (ec53021_3195_1_1206 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_3195_1_1204 P) (ec53021_3195_1_541 P) ec53021_3195_1_198 ec53021_3195_1_309 ec53021_3195_1_324 (ec53021_3195_1_1200 P ec53021_3195_1_24 (ec53021_3195_1_541 P) ec53021_3195_1_291 (ec53021_3195_1_1508 P)) (ec53021_3195_1_1293 P (nat_lit 1048576) (ec53021_3195_1_1619 P))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53021_3195_1_541 P)).2.1 ((ec53021_3195_1_429 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3195_1_9 P) (ec53021_3195_1_1769 P))))))

theorem ec53021_3195_1_2166 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1320 P) (Nat.add ec53021_3195_1_425 ec53021_3195_1_520) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1330 P ec53021_3195_1_193 (ec53021_3195_1_664 P) ec53021_3195_1_425 ec53021_3195_1_520 (ec53021_3195_1_1331 P ec53021_3195_1_113 ec53021_3195_1_331 (nat_lit 38709) (ec53021_3195_1_1323 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2224200)) (ec53021_3195_1_1699 P))) (ec53021_3195_1_1329 P (ec53021_3195_1_628 P) ec53021_3195_1_493 (nat_lit 256) (ec53021_3195_1_1322 P ec53021_3195_1_140 (ec53021_3195_1_628 P) ec53021_3195_1_1019 (ec53021_3195_1_1317 P))) (ec53021_3195_1_2161 P)

theorem ec53021_3195_1_2168 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1320 P) (Nat.mul (Nat.succ (nat_lit 9)) ec53021_3195_1_753) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1326 P ec53021_3195_1_753 Bool.true (nat_lit 9) (ec53021_3195_1_2166 P)

theorem ec53021_3195_1_2170 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1320 P) ec53021_3195_1_485 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1320 P) (Nat.add ec53021_3195_1_808 ec53021_3195_1_485) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1327 P ec53021_3195_1_808 ec53021_3195_1_485 Bool.true Bool.true (ec53021_3195_1_2168 P)

theorem ec53021_3195_1_2172 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3195_1_187 (ec53021_3195_1_541 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10214441984) ec53021_3195_1_168 (ec53021_3195_1_1137 P) (Nat.add ec53021_3195_1_705 ec53021_3195_1_896) ec53021_3195_1_187 (ec53021_3195_1_541 P) (Nat.mul (nat_lit 8860928) ec53021_3195_1_224) (ec53021_3195_1_204 ec53021_3195_1_24) (ec53021_3195_1_1293 P (nat_lit 8860928) (ec53021_3195_1_1619 P)) (ec53021_3195_1_1201 P ec53021_3195_1_24 (ec53021_3195_1_541 P) ec53021_3195_1_291 (ec53021_3195_1_1508 P)) (nat_lit 255) (@Eq.refl.{1} Bool Bool.true) (ec53021_3195_1_2163 P)

theorem ec53021_3195_1_2173 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1421 P) (Nat.add ec53021_3195_1_434 ec53021_3195_1_497) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1425 P ec53021_3195_1_193 (ec53021_3195_1_664 P) ec53021_3195_1_434 ec53021_3195_1_497 (ec53021_3195_1_1448 P (nat_lit 38709) (ec53021_3195_1_1756 P)) (ec53021_3195_1_1430 P (ec53021_3195_1_628 P) ec53021_3195_1_470 (nat_lit 256) (ec53021_3195_1_1417 P ec53021_3195_1_64 (ec53021_3195_1_628 P) (ec53021_3195_1_1165 P) (ec53021_3195_1_1623 P))) (ec53021_3195_1_2161 P)

theorem ec53021_3195_1_2175 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1421 P) (Nat.mul (Nat.succ (nat_lit 31)) ec53021_3195_1_741) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1424 P ec53021_3195_1_741 Bool.true (nat_lit 31) (ec53021_3195_1_2173 P)

theorem ec53021_3195_1_2176 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1320 P) (Nat.add ec53021_3195_1_808 ec53021_3195_1_485) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2170 P (ec53021_3195_1_1326 P ec53021_3195_1_397 Bool.true (nat_lit 272401) (ec53021_3195_1_1330 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3195_1_113 (nat_lit 0) ec53021_3195_1_311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_3195_1_1320 P)) (ec53021_3195_1_1708 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec53021_3195_1_2179 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1421 P) ec53021_3195_1_1279 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1421 P) (Nat.add ec53021_3195_1_782 ec53021_3195_1_1279) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1426 P ec53021_3195_1_782 ec53021_3195_1_1279 Bool.true Bool.true (ec53021_3195_1_2175 P)

theorem ec53021_3195_1_2182 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1213 P) (Nat.add ec53021_3195_1_315 ec53021_3195_1_407) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_1213 P) ec53021_3195_1_187 (ec53021_3195_1_541 P) ec53021_3195_1_315 ec53021_3195_1_407 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_1213 P) ec53021_3195_1_113 ec53021_3195_1_218 (nat_lit 8860928) (ec53021_3195_1_1217 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35443720)) (ec53021_3195_1_1574 P))) (ec53021_3195_1_1211 P ec53021_3195_1_69 (ec53021_3195_1_541 P) (ec53021_3195_1_848 P) (ec53021_3195_1_1221 P)) (ec53021_3195_1_2172 P)

theorem ec53021_3195_1_2183 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1213 P) ec53021_3195_1_626 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1213 P) (Nat.add ec53021_3195_1_614 ec53021_3195_1_626) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1213 P) ec53021_3195_1_614 ec53021_3195_1_626 Bool.true Bool.false (ec53021_3195_1_2182 P)

theorem ec53021_3195_1_2189 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1213 P) (Nat.add ec53021_3195_1_614 ec53021_3195_1_626) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2183 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_3195_1_1213 P) (ec53021_3195_1_579 P) (ec53021_3195_1_548 P) ec53021_3195_1_320 ec53021_3195_1_389 (ec53021_3195_1_1217 P ec53021_3195_1_28 (ec53021_3195_1_579 P) ec53021_3195_1_330 (ec53021_3195_1_1511 P)) (ec53021_3195_1_1217 P ec53021_3195_1_69 (ec53021_3195_1_541 P) (ec53021_3195_1_848 P) (ec53021_3195_1_1221 P)) (ec53021_3195_1_543 P))

theorem ec53021_3195_1_2195 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec53021_3195_1_579 P) ec53021_3195_1_252 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 35443720) ec53021_3195_1_146 (ec53021_3195_1_1151 P) (Nat.add ec53021_3195_1_614 ec53021_3195_1_626) (ec53021_3195_1_579 P) ec53021_3195_1_252 (ec53021_3195_1_170 ec53021_3195_1_28) ec53021_3195_1_364 (ec53021_3195_1_1211 P ec53021_3195_1_28 (ec53021_3195_1_579 P) ec53021_3195_1_330 (ec53021_3195_1_1511 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53021_3195_1_1213 P) ec53021_3195_1_187 ec53021_3195_1_364 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3195_1_1213 P) ec53021_3195_1_113 ec53021_3195_1_261 (nat_lit 8860928) (ec53021_3195_1_1211 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35443720)) (ec53021_3195_1_1574 P)))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec53021_3195_1_2189 P)

theorem ec53021_3195_1_2198 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_941 P) (Nat.add ec53021_3195_1_221 ec53021_3195_1_216) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_958 P (ec53021_3195_1_579 P) ec53021_3195_1_252 ec53021_3195_1_221 ec53021_3195_1_216 (ec53021_3195_1_944 P ec53021_3195_1_37 (ec53021_3195_1_579 P) ec53021_3195_1_326 (ec53021_3195_1_948 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_941 P) ec53021_3195_1_113 ec53021_3195_1_160 (nat_lit 8860928) (ec53021_3195_1_944 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35443716)) (ec53021_3195_1_1385 P))) (ec53021_3195_1_2195 P)

theorem ec53021_3195_1_2199 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_941 P) ec53021_3195_1_375 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_941 P) (Nat.add ec53021_3195_1_515 ec53021_3195_1_375) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_941 P) ec53021_3195_1_515 ec53021_3195_1_375 Bool.true Bool.true (ec53021_3195_1_2198 P)

theorem ec53021_3195_1_2202 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_941 P) (Nat.add ec53021_3195_1_515 ec53021_3195_1_375) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2199 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3195_1_941 P) ec53021_3195_1_257 Bool.true (nat_lit 8860927) (ec53021_3195_1_958 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3195_1_113 (nat_lit 0) ec53021_3195_1_128 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_3195_1_941 P)) (ec53021_3195_1_942 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35443716)) (ec53021_3195_1_1385 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec53021_3195_1_2204 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3195_1_596 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 35443716) ec53021_3195_1_65 (ec53021_3195_1_852 P) (Nat.add ec53021_3195_1_515 ec53021_3195_1_375) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3195_1_596 P) (nat_lit 0) ec53021_3195_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53021_3195_1_941 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53021_3195_1_941 P) (ec53021_3195_1_579 P) ec53021_3195_1_253 (ec53021_3195_1_942 P ec53021_3195_1_37 (ec53021_3195_1_579 P) ec53021_3195_1_326 (ec53021_3195_1_948 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec53021_3195_1_2202 P)

theorem ec53021_3195_1_2205 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (ec53021_3195_1_579 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53021_3195_1_113)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53021_3195_1_579 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec53021_3195_1_113) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_116 (ec53021_3195_1_579 P) ec53021_3195_1_113 (ec53021_3195_1_2204 P)

theorem ec53021_3195_1_2207 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1421 P) (Nat.add ec53021_3195_1_810 ec53021_3195_1_994) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2157 P (ec53021_3195_1_1424 P ec53021_3195_1_961 Bool.false (nat_lit 8191) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3195_1_1421 P) (ec53021_3195_1_966 P) (ec53021_3195_1_1017 P) ec53021_3195_1_759 ec53021_3195_1_442 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_3195_1_1421 P) (ec53021_3195_1_628 P) (ec53021_3195_1_560 P) ec53021_3195_1_454 ec53021_3195_1_487 (ec53021_3195_1_1419 P ec53021_3195_1_64 (ec53021_3195_1_628 P) (ec53021_3195_1_1165 P) (ec53021_3195_1_1623 P)) (ec53021_3195_1_1419 P ec53021_3195_1_158 (ec53021_3195_1_560 P) (ec53021_3195_1_1333 P) (ec53021_3195_1_1420 P))) (ec53021_3195_1_1417 P ec53021_3195_1_19 (ec53021_3195_1_1017 P) ec53021_3195_1_304 (ec53021_3195_1_1709 P)) (ec53021_3195_1_1813 P)))

theorem ec53021_3195_1_2208 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3195_1_746 (ec53021_3195_1_628 P) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53021_3195_1_596 P) ec53021_3195_1_192 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53021_3195_1_596 P) ec53021_3195_1_192) (ec53021_3195_1_628 P) ec53021_3195_1_746 (ec53021_3195_1_2205 P)

theorem ec53021_3195_1_2211 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1320 P) (Nat.add ec53021_3195_1_1023 ec53021_3195_1_1034) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1327 P ec53021_3195_1_1023 ec53021_3195_1_1034 Bool.true Bool.true (ec53021_3195_1_1327 P ec53021_3195_1_512 ec53021_3195_1_783 Bool.false Bool.true (ec53021_3195_1_1326 P ec53021_3195_1_464 Bool.false (nat_lit 2559) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_3195_1_1320 P) ec53021_3195_1_208 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3195_1_391 (nat_lit 0) (ec53021_3195_1_1323 P ec53021_3195_1_0 ec53021_3195_1_208 ec53021_3195_1_295 (ec53021_3195_1_1639 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53021_3195_1_1320 P)) ec53021_3195_1_374)) (ec53021_3195_1_1326 P ec53021_3195_1_734 Bool.true (nat_lit 16383) (ec53021_3195_1_1330 P ec53021_3195_1_592 ec53021_3195_1_201 ec53021_3195_1_507 ec53021_3195_1_396 (ec53021_3195_1_1331 P ec53021_3195_1_549 ec53021_3195_1_481 (nat_lit 10) (ec53021_3195_1_1323 P ec53021_3195_1_72 ec53021_3195_1_549 ec53021_3195_1_593 (ec53021_3195_1_1551 P))) (ec53021_3195_1_1329 P ec53021_3195_1_113 ec53021_3195_1_311 (nat_lit 7) (ec53021_3195_1_1708 P)) ec53021_3195_1_1758))) (ec53021_3195_1_2176 P)

theorem ec53021_3195_1_2219 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3195_1_746 (ec53021_3195_1_628 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2224200) ec53021_3195_1_241 (ec53021_3195_1_1274 P) (Nat.add ec53021_3195_1_1023 ec53021_3195_1_1034) ec53021_3195_1_746 (ec53021_3195_1_628 P) (Nat.add ec53021_3195_1_386 ec53021_3195_1_511) (ec53021_3195_1_276 ec53021_3195_1_140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_3195_1_1320 P) ec53021_3195_1_208 ec53021_3195_1_577 ec53021_3195_1_386 ec53021_3195_1_511 (ec53021_3195_1_1322 P ec53021_3195_1_0 ec53021_3195_1_208 ec53021_3195_1_295 (ec53021_3195_1_1639 P)) (ec53021_3195_1_1329 P ec53021_3195_1_549 ec53021_3195_1_459 (nat_lit 64) (ec53021_3195_1_1322 P ec53021_3195_1_72 ec53021_3195_1_549 ec53021_3195_1_593 (ec53021_3195_1_1551 P)))) (ec53021_3195_1_1323 P ec53021_3195_1_140 (ec53021_3195_1_628 P) ec53021_3195_1_1019 (ec53021_3195_1_1317 P)) (nat_lit 2559) (@Eq.refl.{1} Bool Bool.true) (ec53021_3195_1_2211 P)

theorem ec53021_3195_1_2240 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1262 ec53021_3195_1_1340) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1996 P (ec53021_3195_1_2169 P)

theorem ec53021_3195_1_2243 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) ec53021_3195_1_1545 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1487 ec53021_3195_1_1545) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1636 P ec53021_3195_1_1487 ec53021_3195_1_1545 Bool.true Bool.false (ec53021_3195_1_2240 P)

theorem ec53021_3195_1_2245 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1225 ec53021_3195_1_1342) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2042 P (ec53021_3195_1_2171 P)

theorem ec53021_3195_1_2246 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) ec53021_3195_1_1542 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1484 ec53021_3195_1_1542) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1649 P ec53021_3195_1_1484 ec53021_3195_1_1542 Bool.true Bool.false (ec53021_3195_1_2245 P)

theorem ec53021_3195_1_2257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1365 ec53021_3195_1_1358) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2151 P r (ec53021_3195_1_2162 P r)

theorem ec53021_3195_1_2263 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_1550 ec53021_3195_1_1541) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2216 P (ec53021_3195_1_2148 P)

theorem ec53021_3195_1_2264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1421 P) (Nat.add ec53021_3195_1_782 ec53021_3195_1_1279) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2179 P (ec53021_3195_1_2207 P)

theorem ec53021_3195_1_2267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3195_1_196 (ec53021_3195_1_1043 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 95139456) ec53021_3195_1_239 (ec53021_3195_1_1388 P) (Nat.add ec53021_3195_1_782 ec53021_3195_1_1279) ec53021_3195_1_196 (ec53021_3195_1_1043 P) (Nat.mul (nat_lit 742509) ec53021_3195_1_369) (Nat.mul (nat_lit 256) ec53021_3195_1_412) (ec53021_3195_1_1430 P ec53021_3195_1_113 ec53021_3195_1_369 (nat_lit 742509) (ec53021_3195_1_1417 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 95139456)) (ec53021_3195_1_1752 P))) (ec53021_3195_1_1428 P (ec53021_3195_1_1017 P) ec53021_3195_1_412 (nat_lit 256) (ec53021_3195_1_1419 P ec53021_3195_1_19 (ec53021_3195_1_1017 P) ec53021_3195_1_304 (ec53021_3195_1_1709 P))) (nat_lit 31) (@Eq.refl.{1} Bool Bool.true) (ec53021_3195_1_2264 P)

theorem ec53021_3195_1_2268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1431 ec53021_3195_1_1523) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1959 P r (ec53021_3195_1_2257 P r)

theorem ec53021_3195_1_2270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1400 P) (Nat.add ec53021_3195_1_347 ec53021_3195_1_387) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1408 P ec53021_3195_1_196 (ec53021_3195_1_1043 P) ec53021_3195_1_347 ec53021_3195_1_387 (ec53021_3195_1_1403 P ec53021_3195_1_113 ec53021_3195_1_267 (nat_lit 742509) (ec53021_3195_1_1401 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 194711389184)) (ec53021_3195_1_1705 P))) (ec53021_3195_1_1402 P (ec53021_3195_1_1017 P) ec53021_3195_1_336 (nat_lit 256) (ec53021_3195_1_1397 P ec53021_3195_1_3 (ec53021_3195_1_1017 P) ec53021_3195_1_338 (ec53021_3195_1_1614 P))) (ec53021_3195_1_2267 P)

theorem ec53021_3195_1_2271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1373 P) (Nat.add ec53021_3195_1_384 ec53021_3195_1_489) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1378 P ec53021_3195_1_196 (ec53021_3195_1_1043 P) ec53021_3195_1_384 ec53021_3195_1_489 (ec53021_3195_1_1376 P ec53021_3195_1_113 ec53021_3195_1_345 (nat_lit 742509) (ec53021_3195_1_1369 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30376200)) (ec53021_3195_1_1726 P))) (ec53021_3195_1_1377 P (ec53021_3195_1_1017 P) ec53021_3195_1_466 (nat_lit 256) (ec53021_3195_1_1371 P ec53021_3195_1_78 (ec53021_3195_1_1017 P) ec53021_3195_1_594 (ec53021_3195_1_1597 P))) (ec53021_3195_1_2267 P)

theorem ec53021_3195_1_2272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1400 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec53021_3195_1_610) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1406 P ec53021_3195_1_610 Bool.true (nat_lit 65535) (ec53021_3195_1_2270 P)

theorem ec53021_3195_1_2273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1373 P) (Nat.mul (Nat.succ (nat_lit 9)) ec53021_3195_1_735) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1379 P ec53021_3195_1_735 Bool.true (nat_lit 9) (ec53021_3195_1_2271 P)

theorem ec53021_3195_1_2274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1400 P) ec53021_3195_1_895 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1400 P) (Nat.add ec53021_3195_1_679 ec53021_3195_1_895) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1400 P) ec53021_3195_1_679 ec53021_3195_1_895 Bool.true Bool.true (ec53021_3195_1_2272 P)

theorem ec53021_3195_1_2275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1373 P) ec53021_3195_1_486 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1373 P) (Nat.add ec53021_3195_1_777 ec53021_3195_1_486) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1375 P ec53021_3195_1_777 ec53021_3195_1_486 Bool.true Bool.true (ec53021_3195_1_2273 P)

theorem ec53021_3195_1_2277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53021_3195_1_596 P) ec53021_3195_1_192 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2208 P (ec53021_3195_1_2219 P)

theorem ec53021_3195_1_2278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3195_1_192 (ec53021_3195_1_596 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53021_3195_1_596 P) ec53021_3195_1_192 (ec53021_3195_1_2277 P)

theorem ec53021_3195_1_2279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1373 P) (Nat.add ec53021_3195_1_777 ec53021_3195_1_486) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2275 P (ec53021_3195_1_1379 P ec53021_3195_1_388 Bool.true (nat_lit 7310401) (ec53021_3195_1_1378 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3195_1_113 (nat_lit 0) ec53021_3195_1_317 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_3195_1_1373 P)) (ec53021_3195_1_1751 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec53021_3195_1_2282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1373 P) (Nat.add ec53021_3195_1_1058 ec53021_3195_1_1002) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1375 P ec53021_3195_1_1058 ec53021_3195_1_1002 Bool.true Bool.true (ec53021_3195_1_1375 P ec53021_3195_1_513 ec53021_3195_1_809 Bool.false Bool.true (ec53021_3195_1_1379 P ec53021_3195_1_475 Bool.false (nat_lit 2559) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_3195_1_1373 P) ec53021_3195_1_208 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3195_1_416 (nat_lit 0) (ec53021_3195_1_1369 P ec53021_3195_1_33 ec53021_3195_1_208 ec53021_3195_1_303 (ec53021_3195_1_1701 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53021_3195_1_1373 P)) ec53021_3195_1_374)) (ec53021_3195_1_1379 P ec53021_3195_1_765 Bool.true (nat_lit 16383) (ec53021_3195_1_1378 P ec53021_3195_1_592 ec53021_3195_1_201 ec53021_3195_1_519 ec53021_3195_1_426 (ec53021_3195_1_1376 P ec53021_3195_1_549 ec53021_3195_1_496 (nat_lit 10) (ec53021_3195_1_1369 P ec53021_3195_1_124 ec53021_3195_1_549 (ec53021_3195_1_1264 P) (ec53021_3195_1_1370 P))) (ec53021_3195_1_1377 P ec53021_3195_1_113 ec53021_3195_1_317 (nat_lit 7) (ec53021_3195_1_1751 P)) ec53021_3195_1_1758))) (ec53021_3195_1_2279 P)

theorem ec53021_3195_1_2283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1400 P) (Nat.add ec53021_3195_1_679 ec53021_3195_1_895) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2274 P (ec53021_3195_1_1406 P ec53021_3195_1_855 Bool.true (nat_lit 255) (ec53021_3195_1_1408 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53021_3195_1_1017 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_1006 P) ec53021_3195_1_198) ec53021_3195_1_410 ec53021_3195_1_608 (ec53021_3195_1_1403 P (ec53021_3195_1_1017 P) ec53021_3195_1_296 (nat_lit 65536) (ec53021_3195_1_1401 P ec53021_3195_1_3 (ec53021_3195_1_1017 P) ec53021_3195_1_338 (ec53021_3195_1_1614 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_3195_1_1400 P) (ec53021_3195_1_1006 P) ec53021_3195_1_198 ec53021_3195_1_441 ec53021_3195_1_351 (ec53021_3195_1_1401 P ec53021_3195_1_60 (ec53021_3195_1_996 P) (ec53021_3195_1_1160 P) (ec53021_3195_1_1396 P)) (ec53021_3195_1_1438 P (nat_lit 1048576) (ec53021_3195_1_1743 P))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53021_3195_1_996 P)).2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec53021_3195_1_996 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3195_1_1810 P)))))

theorem ec53021_3195_1_2284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3195_1_746 (ec53021_3195_1_1017 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 30376200) ec53021_3195_1_260 (ec53021_3195_1_1354 P) (Nat.add ec53021_3195_1_1058 ec53021_3195_1_1002) ec53021_3195_1_746 (ec53021_3195_1_1017 P) (Nat.add ec53021_3195_1_431 ec53021_3195_1_521) (ec53021_3195_1_283 ec53021_3195_1_78) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_3195_1_1373 P) ec53021_3195_1_208 ec53021_3195_1_577 ec53021_3195_1_431 ec53021_3195_1_521 (ec53021_3195_1_1371 P ec53021_3195_1_33 ec53021_3195_1_208 ec53021_3195_1_303 (ec53021_3195_1_1701 P)) (ec53021_3195_1_1377 P ec53021_3195_1_549 ec53021_3195_1_504 (nat_lit 64) (ec53021_3195_1_1371 P ec53021_3195_1_124 ec53021_3195_1_549 (ec53021_3195_1_1264 P) (ec53021_3195_1_1370 P)))) (ec53021_3195_1_1369 P ec53021_3195_1_78 (ec53021_3195_1_1017 P) ec53021_3195_1_594 (ec53021_3195_1_1597 P)) (nat_lit 2559) (@Eq.refl.{1} Bool Bool.true) (ec53021_3195_1_2282 P)

theorem ec53021_3195_1_2285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec53021_3195_1_996 P) ec53021_3195_1_210 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 194711389184) ec53021_3195_1_135 (ec53021_3195_1_1374 P) (Nat.add ec53021_3195_1_679 ec53021_3195_1_895) (ec53021_3195_1_996 P) ec53021_3195_1_210 (ec53021_3195_1_182 ec53021_3195_1_60) ec53021_3195_1_305 (ec53021_3195_1_1397 P ec53021_3195_1_60 (ec53021_3195_1_996 P) (ec53021_3195_1_1160 P) (ec53021_3195_1_1396 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53021_3195_1_1400 P) ec53021_3195_1_206 ec53021_3195_1_305 (ec53021_3195_1_1438 P (nat_lit 189033728) (ec53021_3195_1_1743 P))) (nat_lit 255) (@Eq.refl.{1} Bool Bool.true) (ec53021_3195_1_2283 P)

theorem ec53021_3195_1_2286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1189 P) (Nat.add ec53021_3195_1_212 ec53021_3195_1_242) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1203 P (ec53021_3195_1_996 P) ec53021_3195_1_210 ec53021_3195_1_212 ec53021_3195_1_242 (ec53021_3195_1_1198 P ec53021_3195_1_41 (ec53021_3195_1_996 P) ec53021_3195_1_323 (ec53021_3195_1_1195 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_1189 P) ec53021_3195_1_113 ec53021_3195_1_149 (nat_lit 189033728) (ec53021_3195_1_1198 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 756134916)) (ec53021_3195_1_1507 P))) (ec53021_3195_1_2285 P)

theorem ec53021_3195_1_2287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1189 P) ec53021_3195_1_380 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1189 P) (Nat.add ec53021_3195_1_529 ec53021_3195_1_380) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1189 P) ec53021_3195_1_529 ec53021_3195_1_380 Bool.true Bool.true (ec53021_3195_1_2286 P)

theorem ec53021_3195_1_2288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1189 P) (Nat.add ec53021_3195_1_529 ec53021_3195_1_380) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2287 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3195_1_1189 P) ec53021_3195_1_266 Bool.true (nat_lit 189033727) (ec53021_3195_1_1203 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3195_1_113 (nat_lit 0) ec53021_3195_1_166 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_3195_1_1189 P)) (ec53021_3195_1_1192 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 756134916)) (ec53021_3195_1_1507 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec53021_3195_1_2289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3195_1_1006 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 756134916) ec53021_3195_1_89 (ec53021_3195_1_1147 P) (Nat.add ec53021_3195_1_529 ec53021_3195_1_380) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3195_1_1006 P) (nat_lit 0) ec53021_3195_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53021_3195_1_1189 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53021_3195_1_1189 P) (ec53021_3195_1_996 P) ec53021_3195_1_245 (ec53021_3195_1_1192 P ec53021_3195_1_41 (ec53021_3195_1_996 P) ec53021_3195_1_323 (ec53021_3195_1_1195 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec53021_3195_1_2288 P)

theorem ec53021_3195_1_2290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (ec53021_3195_1_996 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53021_3195_1_113)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53021_3195_1_996 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec53021_3195_1_113) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_116 (ec53021_3195_1_996 P) ec53021_3195_1_113 (ec53021_3195_1_2289 P)

theorem ec53021_3195_1_2291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (ec53021_3195_1_996 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53021_3195_1_535 P))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53021_3195_1_996 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) (ec53021_3195_1_535 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_95 (nat_lit 8) (ec53021_3195_1_996 P) (ec53021_3195_1_535 P) (ec53021_3195_1_2289 P)

theorem ec53021_3195_1_2292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3195_1_746 (ec53021_3195_1_1017 P) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53021_3195_1_1006 P) ec53021_3195_1_192 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53021_3195_1_1006 P) ec53021_3195_1_192) (ec53021_3195_1_1017 P) ec53021_3195_1_746 (ec53021_3195_1_2290 P)

theorem ec53021_3195_1_2293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec53021_3195_1_945 P) (ec53021_3195_1_1017 P) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53021_3195_1_1006 P) (ec53021_3195_1_566 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53021_3195_1_1006 P) (ec53021_3195_1_566 P)) (ec53021_3195_1_1017 P) (ec53021_3195_1_945 P) (ec53021_3195_1_2291 P)

theorem ec53021_3195_1_2294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1487 ec53021_3195_1_1545) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2243 P (ec53021_3195_1_2222 P)

theorem ec53021_3195_1_2295 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1484 ec53021_3195_1_1542) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2246 P (ec53021_3195_1_2215 P)

theorem ec53021_3195_1_2297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) ec53021_3195_1_1707 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1668 ec53021_3195_1_1707) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1649 P ec53021_3195_1_1668 ec53021_3195_1_1707 Bool.true Bool.false (ec53021_3195_1_2295 P)

theorem ec53021_3195_1_2298 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) ec53021_3195_1_1742 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1670 ec53021_3195_1_1742) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1636 P ec53021_3195_1_1670 ec53021_3195_1_1742 Bool.true Bool.false (ec53021_3195_1_2294 P)

theorem ec53021_3195_1_2299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_627 ec53021_3195_1_611) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1972 P (ec53021_3195_1_2278 P)

theorem ec53021_3195_1_2300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.mul (Nat.succ (nat_lit 6553599)) ec53021_3195_1_1004) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1664 P ec53021_3195_1_1004 Bool.true (nat_lit 6553599) (ec53021_3195_1_2299 P)

theorem ec53021_3195_1_2302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_654 ec53021_3195_1_642) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2057 P r (ec53021_3195_1_2278 P)

theorem ec53021_3195_1_2303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.mul (Nat.succ (nat_lit 3276799)) ec53021_3195_1_1055) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1684 P r ec53021_3195_1_1055 Bool.true (nat_lit 3276799) (ec53021_3195_1_2302 P r)

theorem ec53021_3195_1_2305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) ec53021_3195_1_1429 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_1078 ec53021_3195_1_1429) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1689 P r ec53021_3195_1_1078 ec53021_3195_1_1429 Bool.true Bool.true (ec53021_3195_1_2303 P r)

theorem ec53021_3195_1_2306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_1233 ec53021_3195_1_1042) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1662 P ec53021_3195_1_1233 ec53021_3195_1_1042 Bool.false Bool.true (ec53021_3195_1_1664 P ec53021_3195_1_1214 Bool.false (nat_lit 199) (ec53021_3195_1_1658 P (ec53021_3195_1_972 P) (ec53021_3195_1_996 P) ec53021_3195_1_766 ec53021_3195_1_893 (ec53021_3195_1_1665 P (ec53021_3195_1_964 P) ec53021_3195_1_766 (ec53021_3195_1_1655 P ec53021_3195_1_360 (ec53021_3195_1_964 P) (ec53021_3195_1_1382 P) (ec53021_3195_1_1801 P))) (ec53021_3195_1_1655 P ec53021_3195_1_531 (ec53021_3195_1_996 P) (ec53021_3195_1_1580 P) (ec53021_3195_1_1657 P)) (ec53021_3195_1_1760 P))) (ec53021_3195_1_2300 P)

theorem ec53021_3195_1_2307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) ec53021_3195_1_1502 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_1393 ec53021_3195_1_1502) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1662 P ec53021_3195_1_1393 ec53021_3195_1_1502 Bool.true Bool.true (ec53021_3195_1_2306 P)

theorem ec53021_3195_1_2310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1573 ec53021_3195_1_1612) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2253 P r (ec53021_3195_1_2268 P r)

theorem ec53021_3195_1_2311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_1667 ec53021_3195_1_1700) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2262 P (ec53021_3195_1_2263 P)

theorem ec53021_3195_1_2312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) ec53021_3195_1_1750 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add ec53021_3195_1_1725 ec53021_3195_1_1750) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1736 P r ec53021_3195_1_1725 ec53021_3195_1_1750 Bool.false Bool.false (ec53021_3195_1_2310 P r)

theorem ec53021_3195_1_2315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec53021_3195_1_979 P) (ec53021_3195_1_560 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2065 P (ec53021_3195_1_2311 P)

theorem ec53021_3195_1_2316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53021_3195_1_535 P) (ec53021_3195_1_634 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53021_3195_1_535 P) (ec53021_3195_1_634 P)) (ec53021_3195_1_560 P) (ec53021_3195_1_979 P) (ec53021_3195_1_16 Bool.true (nat_lit 0) (nat_lit 8) (ec53021_3195_1_535 P) (ec53021_3195_1_579 P) (ec53021_3195_1_1770 P)) (ec53021_3195_1_2315 P)

theorem ec53021_3195_1_2317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec53021_3195_1_634 P) (ec53021_3195_1_535 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53021_3195_1_535 P) (ec53021_3195_1_634 P) (ec53021_3195_1_2316 P)

theorem ec53021_3195_1_2319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_650 ec53021_3195_1_655) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1960 P (ec53021_3195_1_2317 P)

theorem ec53021_3195_1_2320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.mul (Nat.succ (nat_lit 25599)) ec53021_3195_1_1049) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1664 P ec53021_3195_1_1049 Bool.true (nat_lit 25599) (ec53021_3195_1_2319 P)

theorem ec53021_3195_1_2321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) ec53021_3195_1_1422 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_1083 ec53021_3195_1_1422) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1662 P ec53021_3195_1_1083 ec53021_3195_1_1422 Bool.true Bool.true (ec53021_3195_1_2320 P)

theorem ec53021_3195_1_2322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_684 ec53021_3195_1_701) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2049 P r (ec53021_3195_1_2317 P)

theorem ec53021_3195_1_2323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.mul (Nat.succ (nat_lit 12799)) ec53021_3195_1_1090) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1684 P r ec53021_3195_1_1090 Bool.true (nat_lit 12799) (ec53021_3195_1_2322 P r)

theorem ec53021_3195_1_2324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53021_3195_1_1006 P) ec53021_3195_1_192 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2292 P (ec53021_3195_1_2284 P)

theorem ec53021_3195_1_2325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3195_1_192 (ec53021_3195_1_1006 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1012 P ec53021_3195_1_192 (ec53021_3195_1_2324 P)

theorem ec53021_3195_1_2326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) ec53021_3195_1_1247 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_1120 ec53021_3195_1_1247) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1689 P r ec53021_3195_1_1120 ec53021_3195_1_1247 Bool.true Bool.true (ec53021_3195_1_2323 P r)

theorem ec53021_3195_1_2327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_658 ec53021_3195_1_886) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1976 P r (ec53021_3195_1_2325 P)

theorem ec53021_3195_1_2328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1668 ec53021_3195_1_1707) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2297 P (ec53021_3195_1_2304 P)

theorem ec53021_3195_1_2329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.mul (Nat.succ (nat_lit 49)) ec53021_3195_1_1166) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1716 P r ec53021_3195_1_1166 Bool.true (nat_lit 49) (ec53021_3195_1_2327 P r)

theorem ec53021_3195_1_2330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) ec53021_3195_1_1485 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1715 P r) (Nat.add ec53021_3195_1_1180 ec53021_3195_1_1485) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1718 P r ec53021_3195_1_1180 ec53021_3195_1_1485 Bool.true Bool.true (ec53021_3195_1_2329 P r)

theorem ec53021_3195_1_2331 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1670 ec53021_3195_1_1742) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2298 P (ec53021_3195_1_2308 P)

theorem ec53021_3195_1_2332 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec53021_3195_1_945 P) (ec53021_3195_1_1017 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2093 P (ec53021_3195_1_2328 P)

theorem ec53021_3195_1_2333 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec53021_3195_1_1194 P) (ec53021_3195_1_564 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2136 P (ec53021_3195_1_2331 P)

theorem ec53021_3195_1_2334 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53021_3195_1_536 P) (ec53021_3195_1_975 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53021_3195_1_536 P) (ec53021_3195_1_975 P)) (ec53021_3195_1_564 P) (ec53021_3195_1_1194 P) (ec53021_3195_1_106 (ec53021_3195_1_536 P) (ec53021_3195_1_964 P) ((ec53021_3195_1_448 P).1 (ec53021_3195_1_1769 P))) (ec53021_3195_1_2333 P)

theorem ec53021_3195_1_2335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec53021_3195_1_975 P) (ec53021_3195_1_536 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53021_3195_1_536 P) (ec53021_3195_1_975 P) (ec53021_3195_1_2334 P)

theorem ec53021_3195_1_2336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_788 ec53021_3195_1_702) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1870 P (ec53021_3195_1_2335 P)

theorem ec53021_3195_1_2337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_3195_1_1142) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1664 P ec53021_3195_1_1142 Bool.true (nat_lit 99) (ec53021_3195_1_2336 P)

theorem ec53021_3195_1_2338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_857 ec53021_3195_1_743) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1953 P r (ec53021_3195_1_2335 P)

theorem ec53021_3195_1_2339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.mul (Nat.succ (nat_lit 49)) ec53021_3195_1_1174) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1684 P r ec53021_3195_1_1174 Bool.true (nat_lit 49) (ec53021_3195_1_2338 P r)

theorem ec53021_3195_1_2340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) ec53021_3195_1_1497 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_1208 ec53021_3195_1_1497) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1689 P r ec53021_3195_1_1208 ec53021_3195_1_1497 Bool.true Bool.false (ec53021_3195_1_2339 P r)

theorem ec53021_3195_1_2341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53021_3195_1_1006 P) (ec53021_3195_1_566 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2293 P (ec53021_3195_1_2332 P)

theorem ec53021_3195_1_2342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec53021_3195_1_566 P) (ec53021_3195_1_1006 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1012 P (ec53021_3195_1_566 P) (ec53021_3195_1_2341 P)

theorem ec53021_3195_1_2345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_696 ec53021_3195_1_870) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1660 P (ec53021_3195_1_566 P) (ec53021_3195_1_1006 P) ec53021_3195_1_696 ec53021_3195_1_870 (ec53021_3195_1_1661 P (ec53021_3195_1_535 P) ec53021_3195_1_670 (nat_lit 256) (ec53021_3195_1_1653 P ec53021_3195_1_61 (ec53021_3195_1_535 P) (ec53021_3195_1_841 P) (ec53021_3195_1_1821 P))) (ec53021_3195_1_1763 P) (ec53021_3195_1_2342 P)

theorem ec53021_3195_1_2346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_3195_1_1179) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1664 P ec53021_3195_1_1179 Bool.true (nat_lit 99) (ec53021_3195_1_2345 P)

theorem ec53021_3195_1_2347 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) ec53021_3195_1_1163 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_1199 ec53021_3195_1_1163) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1662 P ec53021_3195_1_1199 ec53021_3195_1_1163 Bool.true Bool.true (ec53021_3195_1_2346 P)

theorem ec53021_3195_1_2348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_716 ec53021_3195_1_930) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1863 P r (ec53021_3195_1_2342 P)

theorem ec53021_3195_1_2349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.mul (Nat.succ (nat_lit 49)) ec53021_3195_1_1227) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1684 P r ec53021_3195_1_1227 Bool.true (nat_lit 49) (ec53021_3195_1_2348 P r)

theorem ec53021_3195_1_2350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_1120 ec53021_3195_1_1247) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2326 P r (ec53021_3195_1_2349 P r)

theorem ec53021_3195_1_2351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_1199 ec53021_3195_1_1163) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2347 P (ec53021_3195_1_2337 P)

theorem ec53021_3195_1_2352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_1078 ec53021_3195_1_1429) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2305 P r (ec53021_3195_1_2350 P r)

theorem ec53021_3195_1_2353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) ec53021_3195_1_1547 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1682 P r) (Nat.add ec53021_3195_1_1503 ec53021_3195_1_1547) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1689 P r ec53021_3195_1_1503 ec53021_3195_1_1547 Bool.true Bool.true (ec53021_3195_1_2352 P r)

theorem ec53021_3195_1_2354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_1083 ec53021_3195_1_1422) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2321 P (ec53021_3195_1_2351 P)

theorem ec53021_3195_1_2355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_1393 ec53021_3195_1_1502) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2307 P (ec53021_3195_1_2354 P)

theorem ec53021_3195_1_2356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_1568 ec53021_3195_1_1577) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2244 P (ec53021_3195_1_2355 P)

theorem ec53021_3195_1_2357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec53021_3195_1_991 P) (ec53021_3195_1_1038 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1945 P (ec53021_3195_1_2356 P)

theorem ec53021_3195_1_2358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53021_3195_1_1009 P) (ec53021_3195_1_632 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53021_3195_1_1009 P) (ec53021_3195_1_632 P)) (ec53021_3195_1_1038 P) (ec53021_3195_1_991 P) (ec53021_3195_1_106 (ec53021_3195_1_1009 P) (ec53021_3195_1_595 P) (ec53021_3195_1_1011 P)) (ec53021_3195_1_2357 P)

theorem ec53021_3195_1_2359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec53021_3195_1_632 P) (ec53021_3195_1_1009 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53021_3195_1_1009 P) (ec53021_3195_1_632 P) (ec53021_3195_1_2358 P)

theorem ec53021_3195_1_2360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1605 P r) (Nat.add ec53021_3195_1_495 ec53021_3195_1_488) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1608 P r (ec53021_3195_1_632 P) (ec53021_3195_1_1009 P) ec53021_3195_1_495 ec53021_3195_1_488 (ec53021_3195_1_1609 P r (ec53021_3195_1_595 P) ec53021_3195_1_462 (nat_lit 2) (ec53021_3195_1_1604 P r ec53021_3195_1_44 (ec53021_3195_1_595 P) (ec53021_3195_1_1015 P r) (ec53021_3195_1_1789 P r))) (ec53021_3195_1_1788 P r) (ec53021_3195_1_2359 P)

theorem ec53021_3195_1_2361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1605 P r) (Nat.add ec53021_3195_1_1044 ec53021_3195_1_803) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1607 P r ec53021_3195_1_1044 ec53021_3195_1_803 Bool.false Bool.true (ec53021_3195_1_1611 P r ec53021_3195_1_1008 Bool.false (nat_lit 1) (ec53021_3195_1_1610 P r (ec53021_3195_1_1232 P r) (ec53021_3195_1_1182 P r) ec53021_3195_1_557 ec53021_3195_1_687 (ec53021_3195_1_1604 P r ec53021_3195_1_213 (ec53021_3195_1_1232 P r) (ec53021_3195_1_1552 P r) (ec53021_3195_1_1601 P r)) (ec53021_3195_1_1606 P r (ec53021_3195_1_962 P r) (ec53021_3195_1_595 P) ec53021_3195_1_404 ec53021_3195_1_479 (ec53021_3195_1_1797 P r) (ec53021_3195_1_1603 P r ec53021_3195_1_44 (ec53021_3195_1_595 P) (ec53021_3195_1_1015 P r) (ec53021_3195_1_1789 P r))) (ec53021_3195_1_1183 P r))) (ec53021_3195_1_2360 P r)

theorem ec53021_3195_1_2446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), Not (@LE.le.{0} Real Real.instLE (ec53021_3195_1_1389 P r) (ec53021_3195_1_1009 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (h : Not (@LE.le.{0} Real Real.instLE (ec53021_3195_1_1389 P r) (ec53021_3195_1_1009 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec53021_3195_1_2383 P r) (ec53021_3195_1_632 P) (fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53021_3195_1_2383 P r) (ec53021_3195_1_632 P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 241785163922925834954395800) ec53021_3195_1_590 (ec53021_3195_1_1676 P r) (Nat.add ec53021_3195_1_1666 ec53021_3195_1_1673) (ec53021_3195_1_2269 P r (ec53021_3195_1_2353 P r (ec53021_3195_1_2340 P r (ec53021_3195_1_1689 P r ec53021_3195_1_1234 ec53021_3195_1_1361 Bool.false Bool.false (ec53021_3195_1_2411 P r ec53021_3195_1_1220 Bool.false (nat_lit 49) (ec53021_3195_1_1869 P r (ec53021_3195_1_76 (nat_lit 0) (ec53021_3195_1_2404 P r) (ec53021_3195_1_595 P) (ec53021_3195_1_2400 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r) (Nat.add ec53021_3195_1_647 ec53021_3195_1_792) (ec53021_3195_1_2404 P r) (ec53021_3195_1_595 P) (ec53021_3195_1_203 (nat_lit 1)) ec53021_3195_1_299 (ec53021_3195_1_2417 P r (nat_lit 1) (ec53021_3195_1_2404 P r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec53021_3195_1_2412 P r)) (ec53021_3195_1_2416 P r) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_2418 P r) ec53021_3195_1_647 ec53021_3195_1_792 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_3195_1_2418 P r) (ec53021_3195_1_2405 P r) (ec53021_3195_1_632 P) ec53021_3195_1_401 ec53021_3195_1_403 (ec53021_3195_1_2408 P r ec53021_3195_1_71 (ec53021_3195_1_2405 P r) (ec53021_3195_1_2413 P r) (ec53021_3195_1_2410 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3195_1_2418 P r) (ec53021_3195_1_595 P) ec53021_3195_1_342 (nat_lit 2) (ec53021_3195_1_2417 P r ec53021_3195_1_29 (ec53021_3195_1_595 P) (ec53021_3195_1_1021 P r) (ec53021_3195_1_1694 P r))) h_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3195_1_2418 P r) (ec53021_3195_1_2377 P r) (ec53021_3195_1_2405 P r) ec53021_3195_1_552 ec53021_3195_1_392 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_3195_1_2418 P r) (ec53021_3195_1_2404 P r) (ec53021_3195_1_595 P) ec53021_3195_1_231 ec53021_3195_1_299 (ec53021_3195_1_2408 P r (nat_lit 1) (ec53021_3195_1_2404 P r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec53021_3195_1_2412 P r)) (ec53021_3195_1_2416 P r)) (ec53021_3195_1_2417 P r ec53021_3195_1_71 (ec53021_3195_1_2405 P r) (ec53021_3195_1_2413 P r) (ec53021_3195_1_2410 P r)) (ec53021_3195_1_2399 P r))))))) (ec53021_3195_1_2411 P r ec53021_3195_1_1356 Bool.false (nat_lit 49) (ec53021_3195_1_2029 P r (ec53021_3195_1_76 (nat_lit 2) (ec53021_3195_1_1009 P) (ec53021_3195_1_2404 P r) (ec53021_3195_1_1011 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r) (Nat.add ec53021_3195_1_1332 ec53021_3195_1_1291) (ec53021_3195_1_1009 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec53021_3195_1_2404 P r)) ec53021_3195_1_488 (Nat.mul (nat_lit 4) ec53021_3195_1_415) (ec53021_3195_1_1788 P r) (ec53021_3195_1_1609 P r (ec53021_3195_1_2404 P r) ec53021_3195_1_415 (nat_lit 4) (ec53021_3195_1_2409 P r (nat_lit 1) (ec53021_3195_1_2404 P r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) (ec53021_3195_1_1794 P r))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec53021_3195_1_2414 P r ec53021_3195_1_1332 ec53021_3195_1_1291 Bool.true Bool.true (ec53021_3195_1_2414 P r ec53021_3195_1_867 ec53021_3195_1_1082 Bool.true Bool.false (ec53021_3195_1_2407 P r ec53021_3195_1_819 Bool.true (nat_lit 1) (ec53021_3195_1_1608 P r (ec53021_3195_1_1009 P) (ec53021_3195_1_2419 P r) ec53021_3195_1_503 ec53021_3195_1_530 (ec53021_3195_1_2409 P r ec53021_3195_1_66 (ec53021_3195_1_1009 P) (ec53021_3195_1_1257 P r) (ec53021_3195_1_1779 P r)) (ec53021_3195_1_2406 P r ec53021_3195_1_142 (ec53021_3195_1_2419 P r) (ec53021_3195_1_2403 P r) (ec53021_3195_1_2415 P r)) (ec53021_3195_1_2402 P r h))) (ec53021_3195_1_2407 P r ec53021_3195_1_1048 Bool.false (nat_lit 1) (ec53021_3195_1_1610 P r (ec53021_3195_1_2419 P r) (ec53021_3195_1_1380 P r) ec53021_3195_1_533 ec53021_3195_1_804 (ec53021_3195_1_2409 P r ec53021_3195_1_142 (ec53021_3195_1_2419 P r) (ec53021_3195_1_2403 P r) (ec53021_3195_1_2415 P r)) (ec53021_3195_1_1606 P r (ec53021_3195_1_2405 P r) (ec53021_3195_1_2404 P r) ec53021_3195_1_545 ec53021_3195_1_404 (ec53021_3195_1_2406 P r ec53021_3195_1_213 (ec53021_3195_1_2405 P r) (ec53021_3195_1_1552 P r) (ec53021_3195_1_1601 P r)) (ec53021_3195_1_1797 P r)) (ec53021_3195_1_1381 P r)))) (ec53021_3195_1_2361 P r)))))))))) (@Eq.refl.{1} Bool Bool.true)) fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec53021_3195_1_632 P) (ec53021_3195_1_2383 P r)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4000076) ec53021_3195_1_824 (ec53021_3195_1_1724 P r) (Nat.add ec53021_3195_1_1753 ec53021_3195_1_1776) (ec53021_3195_1_2344 P r (ec53021_3195_1_2312 P r (ec53021_3195_1_2301 P r (ec53021_3195_1_2141 P r (ec53021_3195_1_2258 P r (ec53021_3195_1_1741 P r ec53021_3195_1_1457 Bool.false (nat_lit 3199) (ec53021_3195_1_2237 P r (ec53021_3195_1_106 (ec53021_3195_1_909 P r) (ec53021_3195_1_964 P) (ec53021_3195_1_1812 P r) (ec53021_3195_1_1939 P r (ec53021_3195_1_2281 P r (ec53021_3195_1_2435 P r ec53021_3195_1_1415 ec53021_3195_1_1533 Bool.true Bool.true (ec53021_3195_1_1994 P r (ec53021_3195_1_2432 P r ec53021_3195_1_1123 Bool.true (nat_lit 49) (ec53021_3195_1_2014 P r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec53021_3195_1_1009 P) (ec53021_3195_1_2441 P r) (ec53021_3195_1_2445 P r h) (ec53021_3195_1_1011 P))))) (ec53021_3195_1_2330 P r (ec53021_3195_1_2435 P r ec53021_3195_1_1309 ec53021_3195_1_1273 Bool.true Bool.false (ec53021_3195_1_2432 P r ec53021_3195_1_1298 Bool.true (nat_lit 49) (ec53021_3195_1_2167 P r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec53021_3195_1_2424 P r) (ec53021_3195_1_2422 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r) (Nat.add ec53021_3195_1_329 ec53021_3195_1_984) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3195_1_2424 P r) (nat_lit 0) (ec53021_3195_1_172 ec53021_3195_1_81) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53021_3195_1_2423 P r)) (ec53021_3195_1_2443 P r ec53021_3195_1_81 (ec53021_3195_1_2424 P r) (ec53021_3195_1_2428 P r) (ec53021_3195_1_2437 P r)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec53021_3195_1_2421 P r ec53021_3195_1_329 ec53021_3195_1_984 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_2423 P r) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3195_1_2422 P r) (nat_lit 0) ec53021_3195_1_258 (ec53021_3195_1_2440 P r) (ec53021_3195_1_2433 P r (nat_lit 1) (ec53021_3195_1_2422 P r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53021_3195_1_2420 P r)) (ec53021_3195_1_2400 P r)) (ec53021_3195_1_2421 P r ec53021_3195_1_443 ec53021_3195_1_785 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_3195_1_2423 P r) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3195_1_595 P) (nat_lit 0) ec53021_3195_1_365 (ec53021_3195_1_2440 P r) (ec53021_3195_1_2433 P r ec53021_3195_1_20 (ec53021_3195_1_595 P) (ec53021_3195_1_2444 P r) (ec53021_3195_1_2439 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3195_1_595 P) (ec53021_3195_1_604 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3195_1_2423 P r) (ec53021_3195_1_2434 P r) (ec53021_3195_1_2424 P r) ec53021_3195_1_551 ec53021_3195_1_428 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_3195_1_2423 P r) (ec53021_3195_1_2422 P r) (ec53021_3195_1_595 P) ec53021_3195_1_264 ec53021_3195_1_287 (ec53021_3195_1_2443 P r (nat_lit 1) (ec53021_3195_1_2422 P r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53021_3195_1_2420 P r)) (ec53021_3195_1_2443 P r ec53021_3195_1_20 (ec53021_3195_1_595 P) (ec53021_3195_1_2444 P r) (ec53021_3195_1_2439 P r))) (ec53021_3195_1_2433 P r ec53021_3195_1_81 (ec53021_3195_1_2424 P r) (ec53021_3195_1_2428 P r) (ec53021_3195_1_2437 P r)) (ec53021_3195_1_2430 P r))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r) (Nat.add ec53021_3195_1_835 ec53021_3195_1_656) (ec53021_3195_1_2424 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53021_3195_1_2422 P r)) ec53021_3195_1_395 (Nat.mul (nat_lit 2) ec53021_3195_1_244) (ec53021_3195_1_2442 P r) (ec53021_3195_1_2425 P r (ec53021_3195_1_2422 P r) ec53021_3195_1_244 (nat_lit 2) (ec53021_3195_1_2426 P r (nat_lit 1) (ec53021_3195_1_2422 P r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec53021_3195_1_2427 P r))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_2438 P r) ec53021_3195_1_835 ec53021_3195_1_656 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3195_1_2438 P r) ec53021_3195_1_796 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_3195_1_2438 P r) (ec53021_3195_1_2424 P r) (ec53021_3195_1_2434 P r) ec53021_3195_1_417 ec53021_3195_1_550 (ec53021_3195_1_2426 P r ec53021_3195_1_88 (ec53021_3195_1_2424 P r) (ec53021_3195_1_1253 P r) (ec53021_3195_1_1472 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_3195_1_2438 P r) (ec53021_3195_1_2422 P r) (ec53021_3195_1_595 P) ec53021_3195_1_211 ec53021_3195_1_337 (ec53021_3195_1_2431 P r (nat_lit 1) (ec53021_3195_1_2422 P r) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec53021_3195_1_2427 P r)) (ec53021_3195_1_2431 P r ec53021_3195_1_15 (ec53021_3195_1_595 P) (ec53021_3195_1_2429 P r) (ec53021_3195_1_2436 P r))) (ec53021_3195_1_2430 P r))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_2438 P r) (ec53021_3195_1_632 P) (ec53021_3195_1_2424 P r) ec53021_3195_1_419 ec53021_3195_1_395 (ec53021_3195_1_2425 P r (ec53021_3195_1_595 P) ec53021_3195_1_297 (nat_lit 2) (ec53021_3195_1_2426 P r ec53021_3195_1_15 (ec53021_3195_1_595 P) (ec53021_3195_1_2429 P r) (ec53021_3195_1_2436 P r))) (ec53021_3195_1_2442 P r) h_1)))))) (ec53021_3195_1_2432 P r ec53021_3195_1_1266 Bool.false (nat_lit 49) (ec53021_3195_1_2197 P r (ec53021_3195_1_106 (ec53021_3195_1_2441 P r) (ec53021_3195_1_2424 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3195_1_1009 P) (ec53021_3195_1_2441 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3195_1_1009 P) (ec53021_3195_1_1011 P)) (ec53021_3195_1_2445 P r h)) (ec53021_3195_1_2089 P r))))))))))))))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma second_leak :
    leakage P r.hub + translationBound P + leakage P r.hub ≤ exp (-P.σ.kappa * P.σ.B) := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec53021_3195_1_1389 P r) (ec53021_3195_1_1009 P)) (ec53021_3195_1_2446 P r))

@[reducible] noncomputable def ec53021_3397_1_715 :
    Nat :=
  Nat.add ec53021_3397_1_636 ec53021_3397_1_704

@[reducible] noncomputable def ec53021_3397_1_755 :
    Nat :=
  Nat.add ec53021_3397_1_715 ec53021_3397_1_721

@[reducible] noncomputable def ec53021_3397_1_758 :
    Nat :=
  Nat.add ec53021_3397_1_726 ec53021_3397_1_729

theorem ec53021_3397_1_858 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (ec53021_3397_1_511 P r C) ec53021_3397_1_570 → @LT.lt.{0} Real Real.instLT (ec53021_3397_1_55 P C i) (ec53021_3397_1_511 P r C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_520 ec53021_3397_1_570) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_743 P r C i (ec53021_3397_1_55 P C i) (ec53021_3397_1_511 P r C) ec53021_3397_1_520 ec53021_3397_1_570 (ec53021_3397_1_854 P r C i)

theorem ec53021_3397_1_886 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT (ec53021_3397_1_55 P C i) (ec53021_3397_1_511 P r C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_520 ec53021_3397_1_570) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_858 P r C i (ec53021_3397_1_733 P r C i ec53021_3397_1_391 (ec53021_3397_1_511 P r C) (ec53021_3397_1_725 P r C i) (ec53021_3397_1_762 P r C i))

theorem ec53021_3397_1_898 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3397_1_250 P)) (ec53021_3397_1_413 ec53021_3397_1_229) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (Nat.add (Nat.add ec53021_3397_1_755 ec53021_3397_1_758) (Nat.mul (Nat.succ n) (Nat.add (ec53021_3397_1_413 ec53021_3397_1_229) (Nat.mul (nat_lit 2) ec53021_3397_1_510))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (Nat.add ec53021_3397_1_755 ec53021_3397_1_758) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec53021_3397_1_250 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i) (Nat.add ec53021_3397_1_755 ec53021_3397_1_758) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec53021_3397_1_250 P) (Nat.mul (nat_lit 2) ec53021_3397_1_510) (ec53021_3397_1_413 ec53021_3397_1_229) (ec53021_3397_1_870 P r C i)

theorem ec53021_3397_1_907 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_546 ec53021_3397_1_537) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_906 P r C i (ec53021_3397_1_205 P).2.1

theorem ec53021_3397_1_914 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53021_3397_1_257)) (Nat.mul (nat_lit 100) ec53021_3397_1_466) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_744 P r C i ec53021_3397_1_257 ec53021_3397_1_466 (nat_lit 100) (ec53021_3397_1_910 P r C i)

theorem ec53021_3397_1_918 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.mul (Nat.succ (nat_lit 9830399)) ec53021_3397_1_631) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_736 P r C i ec53021_3397_1_631 Bool.false (nat_lit 9830399) (ec53021_3397_1_907 P r C i)

theorem ec53021_3397_1_925 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) ec53021_3397_1_96 ec53021_3397_1_425 → @LT.lt.{0} Real Real.instLT ec53021_3397_1_268 ec53021_3397_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_477 ec53021_3397_1_425) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_743 P r C i ec53021_3397_1_268 ec53021_3397_1_96 ec53021_3397_1_477 ec53021_3397_1_425 (ec53021_3397_1_914 P r C i)

theorem ec53021_3397_1_926 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) ec53021_3397_1_671 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_635 ec53021_3397_1_671) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_739 P r C i ec53021_3397_1_635 ec53021_3397_1_671 Bool.false Bool.false (ec53021_3397_1_918 P r C i)

theorem ec53021_3397_1_937 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec53021_3397_1_57) (Nat.mul (nat_lit 70) ec53021_3397_1_419) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_746 P r C i (nat_lit 70) (ec53021_3397_1_933 P r C i)

theorem ec53021_3397_1_941 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3397_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add (nat_lit 0) ec53021_3397_1_419) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_743 P r C i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3397_1_57 (nat_lit 0) ec53021_3397_1_419 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_3397_1_730 P r C i)) (ec53021_3397_1_933 P r C i)

theorem ec53021_3397_1_942 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add (nat_lit 0) ec53021_3397_1_419) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_941 P r C i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec53021_3397_1_946 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.mul (Nat.succ (nat_lit 1410816429516470630995066290175)) ec53021_3397_1_427) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_736 P r C i ec53021_3397_1_427 Bool.true (nat_lit 1410816429516470630995066290175) (ec53021_3397_1_942 P r C i)

theorem ec53021_3397_1_947 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3397_1_730 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3397_1_235 P r C) (ec53021_3397_1_409 P)) (Nat.add ec53021_3397_1_574 ec53021_3397_1_424) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_737 P r C i (ec53021_3397_1_235 P r C) (ec53021_3397_1_409 P) ec53021_3397_1_574 ec53021_3397_1_424 (ec53021_3397_1_733 P r C i ec53021_3397_1_396 (ec53021_3397_1_235 P r C) (ec53021_3397_1_727 P r C i) (ec53021_3397_1_731 P r C i)) (ec53021_3397_1_929 P r C i)

theorem ec53021_3397_1_951 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) ec53021_3397_1_584 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_447 ec53021_3397_1_584) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_739 P r C i ec53021_3397_1_447 ec53021_3397_1_584 Bool.true Bool.true (ec53021_3397_1_946 P r C i)

theorem ec53021_3397_1_957 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3397_1_511 P r C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3397_1_235 P r C) (ec53021_3397_1_409 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_572 ec53021_3397_1_611) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_740 P r C i (ec53021_3397_1_511 P r C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3397_1_235 P r C) (ec53021_3397_1_409 P)) ec53021_3397_1_572 ec53021_3397_1_611 (ec53021_3397_1_732 P r C i ec53021_3397_1_391 (ec53021_3397_1_511 P r C) (ec53021_3397_1_725 P r C i) (ec53021_3397_1_762 P r C i)) (ec53021_3397_1_947 P r C i)

theorem ec53021_3397_1_976 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (Nat.add (Nat.add ec53021_3397_1_755 ec53021_3397_1_758) (Nat.mul (Nat.succ n) (Nat.add (ec53021_3397_1_413 ec53021_3397_1_229) (Nat.mul (nat_lit 2) ec53021_3397_1_510))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (Nat.add ec53021_3397_1_755 ec53021_3397_1_758) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec53021_3397_1_250 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_898 P r C i (ec53021_3397_1_880 P r C i)

theorem ec53021_3397_1_977 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (Nat.add (Nat.add ec53021_3397_1_755 ec53021_3397_1_758) (Nat.mul (Nat.succ (nat_lit 9830399999)) (Nat.add (ec53021_3397_1_413 ec53021_3397_1_229) (Nat.mul (nat_lit 2) ec53021_3397_1_510))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (Nat.add ec53021_3397_1_755 ec53021_3397_1_758) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec53021_3397_1_250 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_976 P r C i (nat_lit 9830399999)

theorem ec53021_3397_1_978 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (Nat.add ec53021_3397_1_755 ec53021_3397_1_758) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec53021_3397_1_250 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_977 P r C i (@Eq.refl.{1} Bool Bool.true)

theorem ec53021_3397_1_979 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5643265718065882524728351784960) ec53021_3397_1_410 (ec53021_3397_1_728 P r C i)) (Nat.add ec53021_3397_1_755 ec53021_3397_1_758) Bool.true → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec53021_3397_1_250 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_978 P r C i Bool.true

theorem ec53021_3397_1_1001 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT ec53021_3397_1_268 ec53021_3397_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_477 ec53021_3397_1_425) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_925 P r C i (ec53021_3397_1_937 P r C i)

theorem ec53021_3397_1_1002 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_477 ec53021_3397_1_425) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_1001 P r C i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec53021_3397_1_1003 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.mul (Nat.succ (nat_lit 98303)) ec53021_3397_1_582) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_736 P r C i ec53021_3397_1_582 Bool.true (nat_lit 98303) (ec53021_3397_1_1002 P r C i)

theorem ec53021_3397_1_1016 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_447 ec53021_3397_1_584) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_951 P r C i (ec53021_3397_1_1003 P r C i)

theorem ec53021_3397_1_1018 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) ec53021_3397_1_704 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_636 ec53021_3397_1_704) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_739 P r C i ec53021_3397_1_636 ec53021_3397_1_704 Bool.true Bool.false (ec53021_3397_1_1016 P r C i)

theorem ec53021_3397_1_1024 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_635 ec53021_3397_1_671) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_926 P r C i (ec53021_3397_1_1015 P r C i)

theorem ec53021_3397_1_1025 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) ec53021_3397_1_699 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_703 ec53021_3397_1_699) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_739 P r C i ec53021_3397_1_703 ec53021_3397_1_699 Bool.false Bool.false (ec53021_3397_1_1024 P r C i)

theorem ec53021_3397_1_1030 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_636 ec53021_3397_1_704) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_1018 P r C i (ec53021_3397_1_1022 P r C i)

theorem ec53021_3397_1_1031 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) ec53021_3397_1_721 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_715 ec53021_3397_1_721) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_739 P r C i ec53021_3397_1_715 ec53021_3397_1_721 Bool.true Bool.false (ec53021_3397_1_1030 P r C i)

theorem ec53021_3397_1_1032 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_703 ec53021_3397_1_699) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_1025 P r C i (ec53021_3397_1_1026 P r C i)

theorem ec53021_3397_1_1034 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) ec53021_3397_1_729 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_726 ec53021_3397_1_729) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_739 P r C i ec53021_3397_1_726 ec53021_3397_1_729 Bool.true Bool.true (ec53021_3397_1_1033 P r C i)

theorem ec53021_3397_1_1035 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_715 ec53021_3397_1_721) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_1031 P r C i (ec53021_3397_1_1032 P r C i)

theorem ec53021_3397_1_1036 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) ec53021_3397_1_758 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3397_1_730 P r C i) (Nat.add ec53021_3397_1_755 ec53021_3397_1_758) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3397_1_739 P r C i ec53021_3397_1_755 ec53021_3397_1_758 Bool.true Bool.true (ec53021_3397_1_1035 P r C i)

theorem ec53021_3397_1_1043 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), Not (@LE.le.{0} Real Real.instLE (ec53021_3397_1_506 P r C) (ec53021_3397_1_32 P C i)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (h : Not (@LE.le.{0} Real Real.instLE (ec53021_3397_1_506 P r C) (ec53021_3397_1_32 P C i))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 17504508) ec53021_3397_1_276 (ec53021_3397_1_673 P) (Nat.add ec53021_3397_1_701 ec53021_3397_1_716) (ec53021_3397_1_959 P (ec53021_3397_1_888 P (ec53021_3397_1_808 P (ec53021_3397_1_685 P ec53021_3397_1_540 ec53021_3397_1_595 Bool.false Bool.false (ec53021_3397_1_687 P ec53021_3397_1_531 Bool.false (nat_lit 799) (ec53021_3397_1_682 P (ec53021_3397_1_262 P) (ec53021_3397_1_27 P) ec53021_3397_1_333 ec53021_3397_1_397 (ec53021_3397_1_680 P ec53021_3397_1_83 (ec53021_3397_1_262 P) ec53021_3397_1_317 (ec53021_3397_1_766 P)) (ec53021_3397_1_677 P ec53021_3397_1_255 (ec53021_3397_1_27 P) (ec53021_3397_1_655 P) (ec53021_3397_1_723 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53021_3397_1_251 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec53021_3397_1_22 P) (ec53021_3397_1_753 P)))) (ec53021_3397_1_687 P ec53021_3397_1_594 Bool.false (nat_lit 799) (ec53021_3397_1_778 P (ec53021_3397_1_30 (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec53021_3397_1_250 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3397_1_251 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec53021_3397_1_753 P) (ec53021_3397_1_22 P)) (ec53021_3397_1_979 P r C i (ec53021_3397_1_1036 P r C i (ec53021_3397_1_1034 P r C i (ec53021_3397_1_1019 P r C i (ec53021_3397_1_1040 P r C i ec53021_3397_1_634 ec53021_3397_1_694 Bool.true Bool.true (ec53021_3397_1_1041 P r C i ec53021_3397_1_632 Bool.true (nat_lit 9830399) (ec53021_3397_1_886 P r C i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec53021_3397_1_1037 P C i) (ec53021_3397_1_1039 P r C) (ec53021_3397_1_1042 P r C i h) (ec53021_3397_1_1038 P C i)))) (ec53021_3397_1_1040 P r C i ec53021_3397_1_658 ec53021_3397_1_593 Bool.false Bool.true (ec53021_3397_1_1041 P r C i ec53021_3397_1_657 Bool.false (nat_lit 9830399) (ec53021_3397_1_957 P r C i ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53021_3397_1_223 P r C) (ec53021_3397_1_398 P)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3397_1_1037 P C i) (ec53021_3397_1_1039 P r C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3397_1_1037 P C i) (ec53021_3397_1_1038 P C i)) (ec53021_3397_1_1042 P r C i h))))) (ec53021_3397_1_1014 P r C i)))))))))))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma first_cost (C : Setup P) (i : Label P) :
    C.q * r.hub * exp (start P) ≤ C.rate i := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec53021_3397_1_506 P r C) (ec53021_3397_1_32 P C i)) (ec53021_3397_1_1043 P r C i))

theorem ec53021_3611_1_1326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_286 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 ec53021_3611_1_106) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_981 P r C i ec53021_3611_1_106 (ec53021_3611_1_286 P) (ec53021_3611_1_734 P) (ec53021_3611_1_1313 P r C i)

theorem ec53021_3611_1_1335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec53021_3611_1_598 → @LE.le.{0} Real Real.instLE (ec53021_3611_1_286 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_585 ec53021_3611_1_598) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_991 P r C i (ec53021_3611_1_286 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec53021_3611_1_585 ec53021_3611_1_598 (ec53021_3611_1_1326 P r C i)

theorem ec53021_3611_1_1337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) ec53021_3611_1_292 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 ec53021_3611_1_21) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_980 P r C i ec53021_3611_1_21 ec53021_3611_1_292 ec53021_3611_1_169 (ec53021_3611_1_1333 P r C i)

theorem ec53021_3611_1_1338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3611_1_292) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 ec53021_3611_1_21) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_981 P r C i ec53021_3611_1_21 ec53021_3611_1_292 ec53021_3611_1_169 (ec53021_3611_1_1333 P r C i)

theorem ec53021_3611_1_1343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) ec53021_3611_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_980 P r C i (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 354177486215223391175200)) (ec53021_3611_1_1336 P r C i)

theorem ec53021_3611_1_1344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53021_3611_1_292)) (Nat.mul (nat_lit 100) ec53021_3611_1_542) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_985 P r C i ec53021_3611_1_292 ec53021_3611_1_542 (nat_lit 100) (ec53021_3611_1_1338 P r C i)

theorem ec53021_3611_1_1347 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec53021_3611_1_69) (Nat.mul (nat_lit 70) ec53021_3611_1_521) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_993 P r C i ec53021_3611_1_69 ec53021_3611_1_521 (nat_lit 70) (ec53021_3611_1_1343 P r C i)

theorem ec53021_3611_1_1349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) ec53021_3611_1_112 ec53021_3611_1_549 → @LT.lt.{0} Real Real.instLT ec53021_3611_1_309 ec53021_3611_1_112 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_568 ec53021_3611_1_549) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_990 P r C i ec53021_3611_1_309 ec53021_3611_1_112 ec53021_3611_1_568 ec53021_3611_1_549 (ec53021_3611_1_1344 P r C i)

theorem ec53021_3611_1_1350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3611_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add (nat_lit 0) ec53021_3611_1_521) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_990 P r C i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3611_1_69 (nat_lit 0) ec53021_3611_1_521 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_3611_1_978 P r C i)) (ec53021_3611_1_1343 P r C i)

theorem ec53021_3611_1_1351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add (nat_lit 0) ec53021_3611_1_521) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1350 P r C i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec53021_3611_1_1353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.mul (Nat.succ (nat_lit 88544371553805847756729)) ec53021_3611_1_536) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_988 P r C i ec53021_3611_1_536 Bool.true (nat_lit 88544371553805847756729) (ec53021_3611_1_1351 P r C i)

theorem ec53021_3611_1_1361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real ec53021_3611_1_43 ec53021_3611_1_292 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_710 ec53021_3611_1_550) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_989 P r C i ec53021_3611_1_43 ec53021_3611_1_292 ec53021_3611_1_710 ec53021_3611_1_550 (ec53021_3611_1_981 P r C i ec53021_3611_1_484 ec53021_3611_1_43 (ec53021_3611_1_965 P r C i) (ec53021_3611_1_1011 P r C i)) (ec53021_3611_1_1337 P r C i)

theorem ec53021_3611_1_1362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_710 ec53021_3611_1_550) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1361 P r C i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec53021_3611_1_1368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_3611_1_780) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_988 P r C i ec53021_3611_1_780 Bool.false (nat_lit 99) (ec53021_3611_1_1362 P r C i)

theorem ec53021_3611_1_1373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) ec53021_3611_1_828 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_786 ec53021_3611_1_828) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_983 P r C i ec53021_3611_1_786 ec53021_3611_1_828 Bool.false Bool.false (ec53021_3611_1_1368 P r C i)

theorem ec53021_3611_1_1411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_786 ec53021_3611_1_828) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1373 P r C i (ec53021_3611_1_1204 P r C i)

theorem ec53021_3611_1_1415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE (ec53021_3611_1_286 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_585 ec53021_3611_1_598) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1335 P r C i (ec53021_3611_1_1314 P r C i)

theorem ec53021_3611_1_1416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_585 ec53021_3611_1_598) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1415 P r C i (ec53021_3611_1_29 P)

theorem ec53021_3611_1_1421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.mul (Nat.succ (nat_lit 4799)) ec53021_3611_1_744) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_988 P r C i ec53021_3611_1_744 Bool.false (nat_lit 4799) (ec53021_3611_1_1416 P r C i)

theorem ec53021_3611_1_1425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) ec53021_3611_1_877 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_748 ec53021_3611_1_877) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_983 P r C i ec53021_3611_1_748 ec53021_3611_1_877 Bool.false Bool.false (ec53021_3611_1_1421 P r C i)

theorem ec53021_3611_1_1435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT ec53021_3611_1_309 ec53021_3611_1_112 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_568 ec53021_3611_1_549) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1349 P r C i (ec53021_3611_1_1347 P r C i)

theorem ec53021_3611_1_1436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_568 ec53021_3611_1_549) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1435 P r C i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec53021_3611_1_1437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) ec53021_3611_1_578 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_735 ec53021_3611_1_578) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_983 P r C i ec53021_3611_1_735 ec53021_3611_1_578 Bool.true Bool.true (ec53021_3611_1_1436 P r C i)

theorem ec53021_3611_1_1450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_797 ec53021_3611_1_881) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1377 P r C i (ec53021_3611_1_1411 P r C i)

theorem ec53021_3611_1_1453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_735 ec53021_3611_1_578) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1437 P r C i (ec53021_3611_1_1353 P r C i)

theorem ec53021_3611_1_1454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) ec53021_3611_1_913 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_805 ec53021_3611_1_913) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_983 P r C i ec53021_3611_1_805 ec53021_3611_1_913 Bool.true Bool.false (ec53021_3611_1_1453 P r C i)

theorem ec53021_3611_1_1460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_748 ec53021_3611_1_877) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1425 P r C i (ec53021_3611_1_1442 P r C i)

theorem ec53021_3611_1_1469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_918 ec53021_3611_1_921) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1456 P r C i (ec53021_3611_1_1450 P r C i)

theorem ec53021_3611_1_1472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_805 ec53021_3611_1_913) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1454 P r C i (ec53021_3611_1_1460 P r C i)

theorem ec53021_3611_1_1473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) ec53021_3611_1_961 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_930 ec53021_3611_1_961) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_983 P r C i ec53021_3611_1_930 ec53021_3611_1_961 Bool.true Bool.false (ec53021_3611_1_1472 P r C i)

theorem ec53021_3611_1_1478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_930 ec53021_3611_1_961) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1473 P r C i (ec53021_3611_1_1469 P r C i)

theorem ec53021_3611_1_1479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) ec53021_3611_1_1004 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_1001 ec53021_3611_1_1004) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_983 P r C i ec53021_3611_1_1001 ec53021_3611_1_1004 Bool.true Bool.true (ec53021_3611_1_1478 P r C i)

theorem ec53021_3611_1_1482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), Not (@LE.le.{0} Real Real.instLE (ec53021_3611_1_327 P r C) (ec53021_3611_1_582 P r C i)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (h : Not (@LE.le.{0} Real Real.instLE (ec53021_3611_1_327 P r C) (ec53021_3611_1_582 P r C i))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) (Nat.add ec53021_3611_1_960 ec53021_3611_1_999) (ec53021_3611_1_1462 P r (ec53021_3611_1_1452 P r (ec53021_3611_1_1381 P r (ec53021_3611_1_1247 P r (ec53021_3611_1_1253 P r (ec53021_3611_1_949 P r ec53021_3611_1_800 Bool.false (nat_lit 6399) (ec53021_3611_1_1288 P r (ec53021_3611_1_110 P (ec53021_3611_1_460 P r) (ec53021_3611_1_995 P) (ec53021_3611_1_1359 P r C i (ec53021_3611_1_1479 P r C i (ec53021_3611_1_1477 P r C i (ec53021_3611_1_983 P r C i ec53021_3611_1_933 ec53021_3611_1_920 Bool.true Bool.true (ec53021_3611_1_1407 P r C i (ec53021_3611_1_1424 P r C i (ec53021_3611_1_988 P r C i ec53021_3611_1_795 Bool.true (nat_lit 99) (ec53021_3611_1_1364 P r C i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec53021_3611_1_1481 P r C i) (ec53021_3611_1_1480 P r C) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53021_3611_1_1480 P r C) (ec53021_3611_1_1481 P r C i) h) (ec53021_3611_1_892 P r C i)))))) (ec53021_3611_1_1475 P r C i))))))))))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma outward_cost (C : Setup P) (i : Label P) :
    C.q * r.pad * exp r.hub ≤ leakage P r.hub * C.rate i := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec53021_3611_1_327 P r C) (ec53021_3611_1_582 P r C i)) (ec53021_3611_1_1482 P r C i))

end Plan

/-! ## Assembling on common lists -/

section

variable {C : Setup P} {e : ℕ}

-- The second leg for one channel. We can pad the index set to
-- synchronize lengths. The outer ride, to the pad scale and back,
-- does not depend on label or channel.
theorem second_leg (M : CentralTransport C r.pad e) {k : ℕ}
    (hub : Fin k × M.I → Mask P)
    (outer : Ride C.W hub (fun j => (M.mask j.2).val)
      (C.q * r.pad * exp r.hub) (leakage P r.hub))
    (y : Label P → ℤ) (hy : Admissible P y) :
    CongruentTransport C (fun _ => hub) (fun i j => hub j * central P.s (y i))
      (exp (-P.σ.kappa * P.σ.B)) := by
  have forward := CongruentTransport.of_trip outer.forward (r.outward_cost C)
  have back := (CongruentTransport.of_trip outer.backward (r.outward_cost C)).leftTranslate
    (fun i => central P.s (y i))
  have middle : CongruentTransport C
      (fun _ (j : Fin k × M.I) => (M.mask j.2).val)
      (fun i j => central P.s (y i) * (M.mask j.2).val) (translationBound P) :=
    CongruentTransport.batch fun _ => M.trip y hy
  simp_rw [← central_comm]
  exact ((forward.trans middle).trans back).mono r.second_leak

end

/-! ## Invoking the construction at sufficiently large q -/

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


