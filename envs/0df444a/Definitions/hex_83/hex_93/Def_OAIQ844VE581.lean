-- Prove2me | Definitions.hex_83.hex_93.Def_OAIQ844VE581
-- name    : OAIQ844VE581
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T07:20:10.287485+00:00
-- url     : https://prove2.me/theorems/8393af8d-22ca-5b8a-bcdd-c437947d799d
-- title:
--   Definitions bundle OAIQ844VE581 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 648 declarations of OpenAI's Lean: 330 definitions and 318 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1020`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1041`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1276`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_160`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_162`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_164`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_165`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_166`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_169`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_170`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_174`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_176`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_178`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_179`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_181`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_184`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_185`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_189`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_190`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_195`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_197`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_200` and 290 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_NetworkExistence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/NetworkExistence.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE568` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE586`, `OAIQ844VE588`, `OAIQ844VE589` and `OAIQ844VE590`.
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

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_NetworkExistence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec53021_2221_1_25 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_4 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2221_1_4 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_4 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2221_1_4 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2221_1_4 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_4 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_4 P) → @LE.le.{0} Real Real.instLE (ec53021_2221_1_4 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2221_1_4 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53021_2221_1_4 P)

@[reducible] noncomputable def ec53021_2221_1_27 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_26

@[reducible] noncomputable def ec53021_2221_1_28 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_20

@[reducible] noncomputable def ec53021_2221_1_31 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_26

@[reducible] noncomputable def ec53021_2221_1_32 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_20

@[reducible] noncomputable def ec53021_2221_1_34 :
    Nat :=
  ec53021_2221_1_27 (nat_lit 1)

@[reducible] noncomputable def ec53021_2221_1_39 :
    Nat :=
  ec53021_2221_1_32 (nat_lit 1)

@[reducible] noncomputable def ec53021_2221_1_40 :
    Nat :=
  ec53021_2221_1_28 (nat_lit 1)

@[reducible] noncomputable def ec53021_2221_1_41 :
    Nat :=
  ec53021_2221_1_31 (nat_lit 1)

@[reducible] noncomputable def ec53021_2221_1_45 :
    Nat :=
  ec53021_2221_1_28 ec53021_2221_1_2

@[reducible] noncomputable def ec53021_2221_1_46 :
    Nat :=
  ec53021_2221_1_32 ec53021_2221_1_2

@[reducible] noncomputable def ec53021_2221_1_48 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_2221_1_40

@[reducible] noncomputable def ec53021_2221_1_49 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec53021_2221_1_41

@[reducible] noncomputable def ec53021_2221_1_50 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_2221_1_34

@[reducible] noncomputable def ec53021_2221_1_52 :
    Nat :=
  Nat.mul (nat_lit 64) ec53021_2221_1_39

@[reducible] noncomputable def ec53021_2221_1_53 :
    Nat :=
  ec53021_2221_1_27 ec53021_2221_1_6

@[reducible] noncomputable def ec53021_2221_1_61 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec53021_2221_1_50

@[reducible] noncomputable def ec53021_2221_1_62 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec53021_2221_1_48

theorem ec53021_2221_1_66 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_4 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2221_1_4 P) ec53021_2221_1_23)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2221_1_4 P) ec53021_2221_1_23)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_2221_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_4 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_4 P) → @LE.le.{0} Real Real.instLE (ec53021_2221_1_4 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2221_1_4 P) ec53021_2221_1_23) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2221_1_25 P ec53021_2221_1_23 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec53021_2221_1_67 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_4 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2221_1_4 P) ec53021_2221_1_24)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2221_1_4 P) ec53021_2221_1_24)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_2221_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_4 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_4 P) → @LE.le.{0} Real Real.instLE (ec53021_2221_1_4 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2221_1_4 P) ec53021_2221_1_24) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2221_1_25 P ec53021_2221_1_24 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec53021_2221_1_68 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_4 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2221_1_4 P) ec53021_2221_1_21)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2221_1_4 P) ec53021_2221_1_21)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_2221_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_4 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_4 P) → @LE.le.{0} Real Real.instLE (ec53021_2221_1_4 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2221_1_4 P) ec53021_2221_1_21) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2221_1_25 P ec53021_2221_1_21 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec53021_2221_1_69 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2221_1_4 P) ec53021_2221_1_23)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_2221_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_4 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2221_1_66 P).2.1

@[reducible] noncomputable def ec53021_2221_1_76 :
    Nat :=
  Nat.add ec53021_2221_1_49 ec53021_2221_1_53

@[reducible] noncomputable def ec53021_2221_1_80 :
    Nat :=
  Nat.add ec53021_2221_1_52 ec53021_2221_1_45

theorem ec53021_2221_1_85 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y a b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_82 P) x) a → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_82 P) y) b → @Eq.{1} Real x y → @Eq.{1} Real a b :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53021_2221_1_82 P)

theorem ec53021_2221_1_86 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_82 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53021_2221_1_82 P)

theorem ec53021_2221_1_90 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec53021_2221_1_81 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_81 P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_81 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec53021_2221_1_81 P))) (And (@LT.lt.{0} Real Real.instLT (ec53021_2221_1_81 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec53021_2221_1_81 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_81 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec53021_2221_1_81 P))) (@LE.le.{0} Real Real.instLE (ec53021_2221_1_81 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec53021_2221_1_81 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec53021_2221_1_81 P)

theorem ec53021_2221_1_108 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec53021_2221_1_91) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53021_2221_1_91 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s_lo P)

theorem ec53021_2221_1_113 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec53021_2221_1_75 (ec53021_2221_1_19 P)) (ec53021_2221_1_19 P) Bool.false (nat_lit 64) (nat_lit 1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_2221_1_75 (ec53021_2221_1_19 P) Bool.false (nat_lit 64) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 64))

@[reducible] noncomputable def ec53021_2221_1_118 :
    Nat :=
  Nat.add ec53021_2221_1_62 ec53021_2221_1_80

theorem ec53021_2221_1_121 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec53021_2221_1_114 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_114 P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_114 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec53021_2221_1_114 P))) (And (@LT.lt.{0} Real Real.instLT (ec53021_2221_1_114 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec53021_2221_1_114 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_114 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec53021_2221_1_114 P))) (@LE.le.{0} Real Real.instLE (ec53021_2221_1_114 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec53021_2221_1_114 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec53021_2221_1_114 P)

theorem ec53021_2221_1_127 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_114 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec53021_2221_1_114 P))) (And (@LT.lt.{0} Real Real.instLT (ec53021_2221_1_114 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec53021_2221_1_114 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_114 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec53021_2221_1_114 P))) (@LE.le.{0} Real Real.instLE (ec53021_2221_1_114 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec53021_2221_1_114 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2221_1_121 P).2

theorem ec53021_2221_1_128 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec53021_2221_1_114 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_114 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2221_1_121 P).1

theorem ec53021_2221_1_133 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y a b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) x) a → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) y) b → @Eq.{1} Real x y → @Eq.{1} Real a b :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53021_2221_1_129 P)

theorem ec53021_2221_1_135 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_129 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53021_2221_1_129 P)

theorem ec53021_2221_1_150 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_144 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_144 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53021_2221_1_144 P)

theorem ec53021_2221_1_160 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_82 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_95 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_82 P) (ec53021_2221_1_95 P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_82 P) → @LT.lt.{0} Real Real.instLT (ec53021_2221_1_95 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_82 P) (ec53021_2221_1_95 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_2221_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_95 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_82 P) (ec53021_2221_1_95 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_2221_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec53021_2221_1_95 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_82 P) (ec53021_2221_1_95 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_82 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_95 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_82 P) (ec53021_2221_1_95 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_82 P) → @LE.le.{0} Real Real.instLE (ec53021_2221_1_95 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_82 P) (ec53021_2221_1_95 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_2221_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_95 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_82 P) (ec53021_2221_1_95 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_2221_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec53021_2221_1_95 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_82 P) (ec53021_2221_1_95 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_82 P) → @LE.le.{0} Real Real.instLE (ec53021_2221_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_82 P) (ec53021_2221_1_95 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_95 P) → @LE.le.{0} Real Real.instLE (ec53021_2221_1_95 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_82 P) (ec53021_2221_1_95 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_82 P) (ec53021_2221_1_95 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_82 P) (ec53021_2221_1_95 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_82 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_95 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_82 P) (ec53021_2221_1_95 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_82 P) (ec53021_2221_1_95 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_82 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_95 P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53021_2221_1_82 P) (ec53021_2221_1_95 P)

theorem ec53021_2221_1_175 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_2221_1_26 ec53021_2221_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53021_2221_1_26 ec53021_2221_1_153) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec53021_2221_1_26 ec53021_2221_1_153

theorem ec53021_2221_1_176 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_2221_1_26 ec53021_2221_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53021_2221_1_26 ec53021_2221_1_153) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec53021_2221_1_26 ec53021_2221_1_153

theorem ec53021_2221_1_177 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_2221_1_26 ec53021_2221_1_153 ec53021_2221_1_26 ec53021_2221_1_153 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec53021_2221_1_26 ec53021_2221_1_153

theorem ec53021_2221_1_188 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_181 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_181 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53021_2221_1_181 P)

theorem ec53021_2221_1_201 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec53021_2221_1_20 (ec53021_2221_1_166 P) ec53021_2221_1_20 (ec53021_2221_1_166 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 260) ec53021_2221_1_20 (ec53021_2221_1_166 P)

theorem ec53021_2221_1_202 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec53021_2221_1_20 (ec53021_2221_1_166 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec53021_2221_1_20 (ec53021_2221_1_166 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_20 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 260) ec53021_2221_1_20 (ec53021_2221_1_166 P)

theorem ec53021_2221_1_204 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec53021_2221_1_20 (ec53021_2221_1_166 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec53021_2221_1_20 (ec53021_2221_1_166 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_20 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 260) ec53021_2221_1_20 (ec53021_2221_1_166 P)

theorem ec53021_2221_1_206 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_199 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53021_2221_1_199 P)

theorem ec53021_2221_1_207 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_199 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_2221_1_199 P)

theorem ec53021_2221_1_218 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_129 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_83 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_129 P) → @LT.lt.{0} Real Real.instLT (ec53021_2221_1_83 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_2221_1_129 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_83 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_2221_1_129 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec53021_2221_1_83 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_129 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_83 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_129 P) → @LE.le.{0} Real Real.instLE (ec53021_2221_1_83 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_2221_1_129 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_83 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_2221_1_129 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec53021_2221_1_83 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_129 P) → @LE.le.{0} Real Real.instLE (ec53021_2221_1_129 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_83 P) → @LE.le.{0} Real Real.instLE (ec53021_2221_1_83 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_129 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_83 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_129 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_83 P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53021_2221_1_129 P) (ec53021_2221_1_83 P)

theorem ec53021_2221_1_223 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_129 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_83 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_129 P) → @LE.le.{0} Real Real.instLE (ec53021_2221_1_83 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_2221_1_129 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_83 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_2221_1_129 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec53021_2221_1_83 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_129 P) → @LE.le.{0} Real Real.instLE (ec53021_2221_1_129 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2221_1_83 P) → @LE.le.{0} Real Real.instLE (ec53021_2221_1_83 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_129 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_83 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_129 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_83 P)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2221_1_218 P).2.2.2.2

theorem ec53021_2221_1_238 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_199 P) ec53021_2221_1_48 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_199 P) (Nat.mul (Nat.succ n) ec53021_2221_1_48) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_2221_1_199 P) ec53021_2221_1_48

theorem ec53021_2221_1_242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_236 P) (ec53021_2221_1_236 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53021_2221_1_236 P)

theorem ec53021_2221_1_280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_199 P) ec53021_2221_1_62 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_199 P) ec53021_2221_1_80 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_199 P) (Nat.add ec53021_2221_1_62 ec53021_2221_1_80) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_2221_1_199 P) ec53021_2221_1_62 ec53021_2221_1_80

theorem ec53021_2221_1_285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2221_1_284 P) (ec53021_2221_1_284 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53021_2221_1_284 P)

theorem ec53021_2221_1_338 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_2221_1_26 ec53021_2221_1_153 ec53021_2221_1_6 ec53021_2221_1_56 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec53021_2221_1_26 ec53021_2221_1_153 ec53021_2221_1_6 ec53021_2221_1_103 ec53021_2221_1_56 ec53021_2221_1_177

theorem ec53021_2221_1_355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec53021_2221_1_20 (ec53021_2221_1_166 P) ec53021_2221_1_2 (ec53021_2221_1_55 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 260) ec53021_2221_1_20 (ec53021_2221_1_166 P) ec53021_2221_1_2 (ec53021_2221_1_114 P) (ec53021_2221_1_55 P) (ec53021_2221_1_201 P)

theorem ec53021_2221_1_356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec53021_2221_1_20 (ec53021_2221_1_166 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_114 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_20 ec53021_2221_1_2) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_204 P ec53021_2221_1_2 (ec53021_2221_1_114 P) (ec53021_2221_1_55 P) (ec53021_2221_1_201 P)

theorem ec53021_2221_1_373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec53021_2221_1_20 (ec53021_2221_1_166 P)) (ec53021_2221_1_19 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_20 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_202 P (nat_lit 1) (ec53021_2221_1_19 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260)) (ec53021_2221_1_355 P)

theorem ec53021_2221_1_408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P) ec53021_2221_1_109 (ec53021_2221_1_405 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P)

theorem ec53021_2221_1_409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91228) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_109 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P)

theorem ec53021_2221_1_410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91228) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P)

theorem ec53021_2221_1_412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91228) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_109 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P)

theorem ec53021_2221_1_413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_2221_1_411 P)

theorem ec53021_2221_1_414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_2221_1_411 P)

theorem ec53021_2221_1_415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_2221_1_411 P)

theorem ec53021_2221_1_417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_2221_1_411 P)

theorem ec53021_2221_1_419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_2221_1_411 P)

theorem ec53021_2221_1_420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_2221_1_411 P)

theorem ec53021_2221_1_421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_411 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_2221_1_411 P)

theorem ec53021_2221_1_422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_411 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_2221_1_411 P)

theorem ec53021_2221_1_423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_199 P) (Nat.add ec53021_2221_1_52 ec53021_2221_1_45) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_2221_1_199 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec53021_2221_1_19 P)) (ec53021_2221_1_114 P) ec53021_2221_1_52 ec53021_2221_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_2221_1_199 P) (ec53021_2221_1_19 P) ec53021_2221_1_39 (nat_lit 64) (ec53021_2221_1_204 P (nat_lit 1) (ec53021_2221_1_19 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260)) (ec53021_2221_1_355 P))) (ec53021_2221_1_202 P ec53021_2221_1_2 (ec53021_2221_1_114 P) (ec53021_2221_1_55 P) (ec53021_2221_1_201 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53021_2221_1_114 P) (ec53021_2221_1_19 P) Bool.false (nat_lit 64) (nat_lit 0) (ec53021_2221_1_113 P))

theorem ec53021_2221_1_441 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2221_1_103 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec53021_2221_1_26 ec53021_2221_1_153 (Nat.add ec53021_2221_1_61 ec53021_2221_1_76) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2221_1_103 (nat_lit 0) (ec53021_2221_1_31 ec53021_2221_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53021_2221_1_178) (ec53021_2221_1_176 ec53021_2221_1_6 ec53021_2221_1_103 ec53021_2221_1_56 ec53021_2221_1_177) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_2221_1_178 ec53021_2221_1_61 ec53021_2221_1_76 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_2221_1_178 ec53021_2221_1_50 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_2221_1_178 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2221_1_30 (nat_lit 0) ec53021_2221_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53021_2221_1_178) (ec53021_2221_1_175 (nat_lit 1) ec53021_2221_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53021_2221_1_338) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_2221_1_178 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec53021_2221_1_30) ec53021_2221_1_103 ec53021_2221_1_49 ec53021_2221_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_2221_1_178 ec53021_2221_1_30 ec53021_2221_1_41 (nat_lit 1000000) (ec53021_2221_1_176 (nat_lit 1) ec53021_2221_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53021_2221_1_338)) (ec53021_2221_1_175 ec53021_2221_1_6 ec53021_2221_1_103 ec53021_2221_1_56 ec53021_2221_1_177) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53021_2221_1_103 ec53021_2221_1_30 Bool.false (nat_lit 1000000) (nat_lit 0) ec53021_2221_1_96)))

theorem ec53021_2221_1_443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2221_1_19 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2221_1_103 (ec53021_2221_1_19 P) ec53021_2221_1_441 (ec53021_2221_1_108 P)

theorem ec53021_2221_1_444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_19 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_4 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53021_2221_1_19 P) (ec53021_2221_1_4 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s_hi P) (ec53021_2221_1_443 P)

theorem ec53021_2221_1_445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2221_1_4 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2221_1_19 P) (ec53021_2221_1_4 P) (ec53021_2221_1_443 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s_hi P)

theorem ec53021_2221_1_447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) ec53021_2221_1_164 (ec53021_2221_1_442 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)

theorem ec53021_2221_1_448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_164 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)

theorem ec53021_2221_1_450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_164 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)

theorem ec53021_2221_1_451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31588559104348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31588559104348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31588559104348) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)

theorem ec53021_2221_1_452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_2221_1_449 P)

theorem ec53021_2221_1_453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53021_2221_1_449 P)

theorem ec53021_2221_1_454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_2221_1_449 P)

theorem ec53021_2221_1_455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_2221_1_449 P)

theorem ec53021_2221_1_456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_2221_1_449 P)

theorem ec53021_2221_1_457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_2221_1_449 P)

theorem ec53021_2221_1_458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_2221_1_449 P)

theorem ec53021_2221_1_459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_2221_1_449 P)

theorem ec53021_2221_1_460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_2221_1_449 P)

theorem ec53021_2221_1_461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2221_1_449 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_2221_1_449 P)

theorem ec53021_2221_1_462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2221_1_449 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_2221_1_449 P)

theorem ec53021_2221_1_463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_114 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_19 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 64) (nat_lit 1))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec53021_2221_1_114 P) (ec53021_2221_1_19 P) Bool.false (nat_lit 64) (nat_lit 1) (ec53021_2221_1_113 P) (@Eq.refl.{1} Bool Bool.true)).1 (ec53021_2221_1_443 P)

theorem ec53021_2221_1_464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P) ec53021_2221_1_106 (ec53021_2221_1_402 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_410 P ec53021_2221_1_106 (ec53021_2221_1_101 P) (ec53021_2221_1_402 P) (ec53021_2221_1_408 P)

theorem ec53021_2221_1_466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P) ec53021_2221_1_100 (ec53021_2221_1_400 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_410 P ec53021_2221_1_100 (ec53021_2221_1_120 P) (ec53021_2221_1_400 P) (ec53021_2221_1_464 P)

theorem ec53021_2221_1_467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_18 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_109 ec53021_2221_1_94) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_409 P ec53021_2221_1_94 (ec53021_2221_1_18 P) (ec53021_2221_1_396 P) (ec53021_2221_1_466 P)

theorem ec53021_2221_1_468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P) ec53021_2221_1_94 (ec53021_2221_1_396 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_410 P ec53021_2221_1_94 (ec53021_2221_1_18 P) (ec53021_2221_1_396 P) (ec53021_2221_1_466 P)

theorem ec53021_2221_1_469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P)) (ec53021_2221_1_18 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_109 ec53021_2221_1_94) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_412 P ec53021_2221_1_94 (ec53021_2221_1_18 P) (ec53021_2221_1_396 P) (ec53021_2221_1_466 P)

theorem ec53021_2221_1_470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) ec53021_2221_1_158 (ec53021_2221_1_440 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_451 P ec53021_2221_1_158 (ec53021_2221_1_120 P) (ec53021_2221_1_440 P) (ec53021_2221_1_447 P)

theorem ec53021_2221_1_471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2221_1_218 P).1 ((ec53021_2221_1_127 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 260) ec53021_2221_1_20 (ec53021_2221_1_166 P) ec53021_2221_1_118 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2221_1_114 P) (nat_lit 0) ec53021_2221_1_46 (ec53021_2221_1_206 P) (ec53021_2221_1_356 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec53021_2221_1_280 P Bool.true Bool.false (ec53021_2221_1_238 P Bool.true (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_2221_1_199 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2221_1_19 P) (nat_lit 0) ec53021_2221_1_40 (ec53021_2221_1_207 P) (ec53021_2221_1_373 P) (ec53021_2221_1_443 P))) (ec53021_2221_1_423 P)))) ((ec53021_2221_1_66 P).1 (ec53021_2221_1_445 P))

theorem ec53021_2221_1_472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_2221_1_129 P) (ec53021_2221_1_83 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_129 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_2221_1_83 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2221_1_223 P).2.2.2.2.2.2.1 (ec53021_2221_1_471 P)

theorem ec53021_2221_1_473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P) ec53021_2221_1_84 (ec53021_2221_1_391 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_410 P ec53021_2221_1_84 (ec53021_2221_1_138 P) (ec53021_2221_1_391 P) (ec53021_2221_1_468 P)

theorem ec53021_2221_1_474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P) ec53021_2221_1_77 (ec53021_2221_1_390 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_410 P ec53021_2221_1_77 (ec53021_2221_1_93 P) (ec53021_2221_1_390 P) (ec53021_2221_1_473 P)

theorem ec53021_2221_1_475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P) ec53021_2221_1_74 (ec53021_2221_1_377 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_410 P ec53021_2221_1_74 (ec53021_2221_1_240 P) (ec53021_2221_1_377 P) (ec53021_2221_1_474 P)

theorem ec53021_2221_1_476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) ec53021_2221_1_156 (ec53021_2221_1_439 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_451 P ec53021_2221_1_156 (ec53021_2221_1_18 P) (ec53021_2221_1_439 P) (ec53021_2221_1_470 P)

theorem ec53021_2221_1_477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P) ec53021_2221_1_72 (ec53021_2221_1_358 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_410 P ec53021_2221_1_72 (ec53021_2221_1_194 P) (ec53021_2221_1_358 P) (ec53021_2221_1_475 P)

theorem ec53021_2221_1_478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P) ec53021_2221_1_64 (ec53021_2221_1_331 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_410 P ec53021_2221_1_64 ec53021_2221_1_13 (ec53021_2221_1_331 P) (ec53021_2221_1_477 P)

theorem ec53021_2221_1_479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P) ec53021_2221_1_57 (ec53021_2221_1_300 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_410 P ec53021_2221_1_57 (ec53021_2221_1_92 P) (ec53021_2221_1_300 P) (ec53021_2221_1_478 P)

theorem ec53021_2221_1_480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) ec53021_2221_1_147 (ec53021_2221_1_438 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_451 P ec53021_2221_1_147 ec53021_2221_1_12 (ec53021_2221_1_438 P) (ec53021_2221_1_476 P)

theorem ec53021_2221_1_481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P) ec53021_2221_1_51 (ec53021_2221_1_271 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_410 P ec53021_2221_1_51 ec53021_2221_1_16 (ec53021_2221_1_271 P) (ec53021_2221_1_479 P)

theorem ec53021_2221_1_482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P) ec53021_2221_1_35 (ec53021_2221_1_197 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_410 P ec53021_2221_1_35 ec53021_2221_1_88 (ec53021_2221_1_197 P) (ec53021_2221_1_481 P)

theorem ec53021_2221_1_483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2221_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_109 ec53021_2221_1_35) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_409 P ec53021_2221_1_35 ec53021_2221_1_88 (ec53021_2221_1_197 P) (ec53021_2221_1_481 P)

theorem ec53021_2221_1_484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P)) ec53021_2221_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_109 ec53021_2221_1_35) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_412 P ec53021_2221_1_35 ec53021_2221_1_88 (ec53021_2221_1_197 P) (ec53021_2221_1_481 P)

theorem ec53021_2221_1_486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_33 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_109 ec53021_2221_1_17) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_409 P ec53021_2221_1_17 (ec53021_2221_1_33 P) (ec53021_2221_1_145 P) (ec53021_2221_1_482 P)

theorem ec53021_2221_1_487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P) ec53021_2221_1_17 (ec53021_2221_1_145 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_410 P ec53021_2221_1_17 (ec53021_2221_1_33 P) (ec53021_2221_1_145 P) (ec53021_2221_1_482 P)

theorem ec53021_2221_1_488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P)) (ec53021_2221_1_33 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_109 ec53021_2221_1_17) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_412 P ec53021_2221_1_17 (ec53021_2221_1_33 P) (ec53021_2221_1_145 P) (ec53021_2221_1_482 P)

theorem ec53021_2221_1_495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P)) (ec53021_2221_1_89 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_109 ec53021_2221_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_412 P ec53021_2221_1_7 (ec53021_2221_1_89 P) ec53021_2221_1_58 (ec53021_2221_1_487 P)

theorem ec53021_2221_1_496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_89 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_109 ec53021_2221_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_409 P ec53021_2221_1_7 (ec53021_2221_1_89 P) ec53021_2221_1_58 (ec53021_2221_1_487 P)

theorem ec53021_2221_1_497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P) ec53021_2221_1_7 ec53021_2221_1_58 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_410 P ec53021_2221_1_7 (ec53021_2221_1_89 P) ec53021_2221_1_58 (ec53021_2221_1_487 P)

theorem ec53021_2221_1_502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) ec53021_2221_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_164 ec53021_2221_1_140) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_448 P ec53021_2221_1_140 ec53021_2221_1_14 (ec53021_2221_1_437 P) (ec53021_2221_1_480 P)

theorem ec53021_2221_1_503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2221_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_164 ec53021_2221_1_140) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_450 P ec53021_2221_1_140 ec53021_2221_1_14 (ec53021_2221_1_437 P) (ec53021_2221_1_480 P)

theorem ec53021_2221_1_504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) ec53021_2221_1_140 (ec53021_2221_1_437 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_451 P ec53021_2221_1_140 ec53021_2221_1_14 (ec53021_2221_1_437 P) (ec53021_2221_1_480 P)

theorem ec53021_2221_1_505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2221_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_109 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_409 P (nat_lit 1) ec53021_2221_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 91228)) (ec53021_2221_1_497 P)

theorem ec53021_2221_1_506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91228) ec53021_2221_1_109 (ec53021_2221_1_405 P)) ec53021_2221_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_109 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_412 P (nat_lit 1) ec53021_2221_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 91228)) (ec53021_2221_1_497 P)

theorem ec53021_2221_1_518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_138 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_164 ec53021_2221_1_134) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_450 P ec53021_2221_1_134 (ec53021_2221_1_138 P) (ec53021_2221_1_436 P) (ec53021_2221_1_504 P)

theorem ec53021_2221_1_519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (ec53021_2221_1_138 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_164 ec53021_2221_1_134) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_448 P ec53021_2221_1_134 (ec53021_2221_1_138 P) (ec53021_2221_1_436 P) (ec53021_2221_1_504 P)

theorem ec53021_2221_1_520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) ec53021_2221_1_134 (ec53021_2221_1_436 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_451 P ec53021_2221_1_134 (ec53021_2221_1_138 P) (ec53021_2221_1_436 P) (ec53021_2221_1_504 P)

theorem ec53021_2221_1_530 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) ec53021_2221_1_124 (ec53021_2221_1_434 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_451 P ec53021_2221_1_124 ec53021_2221_1_107 (ec53021_2221_1_434 P) (ec53021_2221_1_520 P)

theorem ec53021_2221_1_531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2221_1_107) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_164 ec53021_2221_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_450 P ec53021_2221_1_124 ec53021_2221_1_107 (ec53021_2221_1_434 P) (ec53021_2221_1_520 P)

theorem ec53021_2221_1_532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) ec53021_2221_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_164 ec53021_2221_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_448 P ec53021_2221_1_124 ec53021_2221_1_107 (ec53021_2221_1_434 P) (ec53021_2221_1_520 P)

theorem ec53021_2221_1_545 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (ec53021_2221_1_240 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_164 ec53021_2221_1_115) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_448 P ec53021_2221_1_115 (ec53021_2221_1_240 P) (ec53021_2221_1_433 P) (ec53021_2221_1_530 P)

theorem ec53021_2221_1_546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_240 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_164 ec53021_2221_1_115) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_450 P ec53021_2221_1_115 (ec53021_2221_1_240 P) (ec53021_2221_1_433 P) (ec53021_2221_1_530 P)

theorem ec53021_2221_1_547 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) ec53021_2221_1_115 (ec53021_2221_1_433 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_451 P ec53021_2221_1_115 (ec53021_2221_1_240 P) (ec53021_2221_1_433 P) (ec53021_2221_1_530 P)

theorem ec53021_2221_1_554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (ec53021_2221_1_230 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_164 ec53021_2221_1_110) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_448 P ec53021_2221_1_110 (ec53021_2221_1_230 P) (ec53021_2221_1_430 P) (ec53021_2221_1_547 P)

theorem ec53021_2221_1_555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_230 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_164 ec53021_2221_1_110) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_450 P ec53021_2221_1_110 (ec53021_2221_1_230 P) (ec53021_2221_1_430 P) (ec53021_2221_1_547 P)

theorem ec53021_2221_1_556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) ec53021_2221_1_110 (ec53021_2221_1_430 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_451 P ec53021_2221_1_110 (ec53021_2221_1_230 P) (ec53021_2221_1_430 P) (ec53021_2221_1_547 P)

theorem ec53021_2221_1_566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) ec53021_2221_1_104 (ec53021_2221_1_428 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_451 P ec53021_2221_1_104 (ec53021_2221_1_294 P) (ec53021_2221_1_428 P) (ec53021_2221_1_556 P)

theorem ec53021_2221_1_567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_294 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_164 ec53021_2221_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_450 P ec53021_2221_1_104 (ec53021_2221_1_294 P) (ec53021_2221_1_428 P) (ec53021_2221_1_556 P)

theorem ec53021_2221_1_568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (ec53021_2221_1_294 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_164 ec53021_2221_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_448 P ec53021_2221_1_104 (ec53021_2221_1_294 P) (ec53021_2221_1_428 P) (ec53021_2221_1_556 P)

theorem ec53021_2221_1_578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_187 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_164 ec53021_2221_1_102) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_450 P ec53021_2221_1_102 (ec53021_2221_1_187 P) (ec53021_2221_1_424 P) (ec53021_2221_1_566 P)

theorem ec53021_2221_1_579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) ec53021_2221_1_102 (ec53021_2221_1_424 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_451 P ec53021_2221_1_102 (ec53021_2221_1_187 P) (ec53021_2221_1_424 P) (ec53021_2221_1_566 P)

theorem ec53021_2221_1_580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (ec53021_2221_1_187 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_164 ec53021_2221_1_102) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_448 P ec53021_2221_1_102 (ec53021_2221_1_187 P) (ec53021_2221_1_424 P) (ec53021_2221_1_566 P)

theorem ec53021_2221_1_583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_297 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_164 ec53021_2221_1_98) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_450 P ec53021_2221_1_98 (ec53021_2221_1_297 P) (ec53021_2221_1_403 P) (ec53021_2221_1_579 P)

theorem ec53021_2221_1_584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) ec53021_2221_1_98 (ec53021_2221_1_403 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_451 P ec53021_2221_1_98 (ec53021_2221_1_297 P) (ec53021_2221_1_403 P) (ec53021_2221_1_579 P)

theorem ec53021_2221_1_585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (ec53021_2221_1_297 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_164 ec53021_2221_1_98) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_448 P ec53021_2221_1_98 (ec53021_2221_1_297 P) (ec53021_2221_1_403 P) (ec53021_2221_1_579 P)

theorem ec53021_2221_1_590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_284 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_164 ec53021_2221_1_87) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_450 P ec53021_2221_1_87 (ec53021_2221_1_284 P) (ec53021_2221_1_393 P) (ec53021_2221_1_584 P)

theorem ec53021_2221_1_591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (ec53021_2221_1_284 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_164 ec53021_2221_1_87) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_448 P ec53021_2221_1_87 (ec53021_2221_1_284 P) (ec53021_2221_1_393 P) (ec53021_2221_1_584 P)

theorem ec53021_2221_1_592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) ec53021_2221_1_87 (ec53021_2221_1_393 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_451 P ec53021_2221_1_87 (ec53021_2221_1_284 P) (ec53021_2221_1_393 P) (ec53021_2221_1_584 P)

theorem ec53021_2221_1_597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_243 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_164 ec53021_2221_1_78) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_450 P ec53021_2221_1_78 (ec53021_2221_1_243 P) (ec53021_2221_1_389 P) (ec53021_2221_1_592 P)

theorem ec53021_2221_1_598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (ec53021_2221_1_243 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_164 ec53021_2221_1_78) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_448 P ec53021_2221_1_78 (ec53021_2221_1_243 P) (ec53021_2221_1_389 P) (ec53021_2221_1_592 P)

theorem ec53021_2221_1_599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) ec53021_2221_1_78 (ec53021_2221_1_389 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_451 P ec53021_2221_1_78 (ec53021_2221_1_243 P) (ec53021_2221_1_389 P) (ec53021_2221_1_592 P)

theorem ec53021_2221_1_602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (ec53021_2221_1_236 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_164 ec53021_2221_1_73) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_448 P ec53021_2221_1_73 (ec53021_2221_1_236 P) (ec53021_2221_1_375 P) (ec53021_2221_1_599 P)

theorem ec53021_2221_1_603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) ec53021_2221_1_73 (ec53021_2221_1_375 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_451 P ec53021_2221_1_73 (ec53021_2221_1_236 P) (ec53021_2221_1_375 P) (ec53021_2221_1_599 P)

theorem ec53021_2221_1_604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_236 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_164 ec53021_2221_1_73) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_450 P ec53021_2221_1_73 (ec53021_2221_1_236 P) (ec53021_2221_1_375 P) (ec53021_2221_1_599 P)

theorem ec53021_2221_1_607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (ec53021_2221_1_250 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_164 ec53021_2221_1_71) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_448 P ec53021_2221_1_71 (ec53021_2221_1_250 P) (ec53021_2221_1_332 P) (ec53021_2221_1_603 P)

theorem ec53021_2221_1_608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) ec53021_2221_1_71 (ec53021_2221_1_332 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_451 P ec53021_2221_1_71 (ec53021_2221_1_250 P) (ec53021_2221_1_332 P) (ec53021_2221_1_603 P)

theorem ec53021_2221_1_609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_250 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_164 ec53021_2221_1_71) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_450 P ec53021_2221_1_71 (ec53021_2221_1_250 P) (ec53021_2221_1_332 P) (ec53021_2221_1_603 P)

theorem ec53021_2221_1_612 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) ec53021_2221_1_65 (ec53021_2221_1_316 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_451 P ec53021_2221_1_65 ec53021_2221_1_15 (ec53021_2221_1_316 P) (ec53021_2221_1_608 P)

theorem ec53021_2221_1_613 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) ec53021_2221_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_164 ec53021_2221_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_448 P ec53021_2221_1_65 ec53021_2221_1_15 (ec53021_2221_1_316 P) (ec53021_2221_1_608 P)

theorem ec53021_2221_1_614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2221_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_164 ec53021_2221_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_450 P ec53021_2221_1_65 ec53021_2221_1_15 (ec53021_2221_1_316 P) (ec53021_2221_1_608 P)

theorem ec53021_2221_1_619 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2221_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_164 ec53021_2221_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_450 P ec53021_2221_1_59 ec53021_2221_1_13 (ec53021_2221_1_301 P) (ec53021_2221_1_612 P)

theorem ec53021_2221_1_620 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) ec53021_2221_1_59 (ec53021_2221_1_301 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_451 P ec53021_2221_1_59 ec53021_2221_1_13 (ec53021_2221_1_301 P) (ec53021_2221_1_612 P)

theorem ec53021_2221_1_621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) ec53021_2221_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_164 ec53021_2221_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_448 P ec53021_2221_1_59 ec53021_2221_1_13 (ec53021_2221_1_301 P) (ec53021_2221_1_612 P)

theorem ec53021_2221_1_625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) ec53021_2221_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_164 ec53021_2221_1_54) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_448 P ec53021_2221_1_54 ec53021_2221_1_16 (ec53021_2221_1_272 P) (ec53021_2221_1_620 P)

theorem ec53021_2221_1_626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) ec53021_2221_1_54 (ec53021_2221_1_272 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_451 P ec53021_2221_1_54 ec53021_2221_1_16 (ec53021_2221_1_272 P) (ec53021_2221_1_620 P)

theorem ec53021_2221_1_627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2221_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_164 ec53021_2221_1_54) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_450 P ec53021_2221_1_54 ec53021_2221_1_16 (ec53021_2221_1_272 P) (ec53021_2221_1_620 P)

theorem ec53021_2221_1_629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) ec53021_2221_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_164 ec53021_2221_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_448 P ec53021_2221_1_38 ec53021_2221_1_88 (ec53021_2221_1_196 P) (ec53021_2221_1_626 P)

theorem ec53021_2221_1_630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2221_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_164 ec53021_2221_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_450 P ec53021_2221_1_38 ec53021_2221_1_88 (ec53021_2221_1_196 P) (ec53021_2221_1_626 P)

theorem ec53021_2221_1_631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) ec53021_2221_1_38 (ec53021_2221_1_196 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_451 P ec53021_2221_1_38 ec53021_2221_1_88 (ec53021_2221_1_196 P) (ec53021_2221_1_626 P)

theorem ec53021_2221_1_634 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_33 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_164 ec53021_2221_1_22) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_450 P ec53021_2221_1_22 (ec53021_2221_1_33 P) (ec53021_2221_1_143 P) (ec53021_2221_1_631 P)

theorem ec53021_2221_1_635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) ec53021_2221_1_22 (ec53021_2221_1_143 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_451 P ec53021_2221_1_22 (ec53021_2221_1_33 P) (ec53021_2221_1_143 P) (ec53021_2221_1_631 P)

theorem ec53021_2221_1_636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (ec53021_2221_1_33 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_164 ec53021_2221_1_22) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_448 P ec53021_2221_1_22 (ec53021_2221_1_33 P) (ec53021_2221_1_143 P) (ec53021_2221_1_631 P)

theorem ec53021_2221_1_640 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (ec53021_2221_1_89 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_164 ec53021_2221_1_5) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_448 P ec53021_2221_1_5 (ec53021_2221_1_89 P) ec53021_2221_1_60 (ec53021_2221_1_635 P)

theorem ec53021_2221_1_641 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P) ec53021_2221_1_5 ec53021_2221_1_60 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_451 P ec53021_2221_1_5 (ec53021_2221_1_89 P) ec53021_2221_1_60 (ec53021_2221_1_635 P)

theorem ec53021_2221_1_642 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2221_1_89 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_164 ec53021_2221_1_5) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_450 P ec53021_2221_1_5 (ec53021_2221_1_89 P) ec53021_2221_1_60 (ec53021_2221_1_635 P)

theorem ec53021_2221_1_647 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2221_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2221_1_164 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_450 P (nat_lit 1) ec53021_2221_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 31588559104348)) (ec53021_2221_1_641 P)

theorem ec53021_2221_1_648 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31588559104348) ec53021_2221_1_164 (ec53021_2221_1_442 P)) ec53021_2221_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2221_1_164 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2221_1_448 P (nat_lit 1) ec53021_2221_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 31588559104348)) (ec53021_2221_1_641 P)

theorem ec53021_2381_1_20 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2381_1_0 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2381_1_0 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2381_1_0 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2381_1_0 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2381_1_0 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2381_1_0 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2381_1_0 P) → @LE.le.{0} Real Real.instLE (ec53021_2381_1_0 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2381_1_0 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec53021_2381_1_0 P)

@[reducible] noncomputable def ec53021_2381_1_34 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_30

@[reducible] noncomputable def ec53021_2381_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_21

@[reducible] noncomputable def ec53021_2381_1_39 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_21

@[reducible] noncomputable def ec53021_2381_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_30

@[reducible] noncomputable def ec53021_2381_1_43 :
    Nat :=
  ec53021_2381_1_39 (nat_lit 1)

@[reducible] noncomputable def ec53021_2381_1_47 :
    Nat :=
  ec53021_2381_1_34 (nat_lit 1)

@[reducible] noncomputable def ec53021_2381_1_50 :
    Nat :=
  ec53021_2381_1_40 (nat_lit 1)

@[reducible] noncomputable def ec53021_2381_1_57 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_2381_1_47

@[reducible] noncomputable def ec53021_2381_1_59 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec53021_2381_1_50

@[reducible] noncomputable def ec53021_2381_1_60 :
    Nat :=
  ec53021_2381_1_36 ec53021_2381_1_10

@[reducible] noncomputable def ec53021_2381_1_62 :
    Nat :=
  ec53021_2381_1_34 ec53021_2381_1_5

@[reducible] noncomputable def ec53021_2381_1_71 :
    Nat :=
  Nat.mul (nat_lit 1000) ec53021_2381_1_60

@[reducible] noncomputable def ec53021_2381_1_75 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec53021_2381_1_57

theorem ec53021_2381_1_84 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2381_1_0 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2381_1_0 P) ec53021_2381_1_22)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2381_1_0 P) ec53021_2381_1_22)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_2381_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2381_1_0 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2381_1_0 P) → @LE.le.{0} Real Real.instLE (ec53021_2381_1_0 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2381_1_0 P) ec53021_2381_1_22) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2381_1_20 P ec53021_2381_1_22 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec53021_2381_1_96 :
    Nat :=
  Nat.add ec53021_2381_1_59 ec53021_2381_1_62

@[reducible] noncomputable def ec53021_2381_1_101 :
    Nat :=
  Nat.add ec53021_2381_1_71 ec53021_2381_1_43

@[reducible] noncomputable def ec53021_2381_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_123

@[reducible] noncomputable def ec53021_2381_1_127 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_123

@[reducible] noncomputable def ec53021_2381_1_129 :
    Nat :=
  ec53021_2381_1_127 (nat_lit 1)

@[reducible] noncomputable def ec53021_2381_1_130 :
    Nat :=
  ec53021_2381_1_126 (nat_lit 1)

@[reducible] noncomputable def ec53021_2381_1_133 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_2381_1_129

@[reducible] noncomputable def ec53021_2381_1_134 :
    Nat :=
  ec53021_2381_1_127 ec53021_2381_1_2

@[reducible] noncomputable def ec53021_2381_1_135 :
    Nat :=
  ec53021_2381_1_126 ec53021_2381_1_2

@[reducible] noncomputable def ec53021_2381_1_137 :
    Nat :=
  ec53021_2381_1_127 ec53021_2381_1_28

@[reducible] noncomputable def ec53021_2381_1_138 :
    Nat :=
  ec53021_2381_1_126 ec53021_2381_1_28

@[reducible] noncomputable def ec53021_2381_1_139 :
    Nat :=
  Nat.mul (nat_lit 594) ec53021_2381_1_135

@[reducible] noncomputable def ec53021_2381_1_141 :
    Nat :=
  ec53021_2381_1_8 ec53021_2381_1_133

@[reducible] noncomputable def ec53021_2381_1_142 :
    Nat :=
  ec53021_2381_1_126 ec53021_2381_1_53

@[reducible] noncomputable def ec53021_2381_1_145 :
    Nat :=
  ec53021_2381_1_127 ec53021_2381_1_53

@[reducible] noncomputable def ec53021_2381_1_149 :
    Nat :=
  ec53021_2381_1_127 ec53021_2381_1_65

@[reducible] noncomputable def ec53021_2381_1_150 :
    Nat :=
  Nat.mul (nat_lit 4) ec53021_2381_1_145

@[reducible] noncomputable def ec53021_2381_1_153 :
    Nat :=
  ec53021_2381_1_126 ec53021_2381_1_65

@[reducible] noncomputable def ec53021_2381_1_154 :
    Nat :=
  ec53021_2381_1_126 ec53021_2381_1_73

@[reducible] noncomputable def ec53021_2381_1_156 :
    Nat :=
  ec53021_2381_1_127 ec53021_2381_1_73

@[reducible] noncomputable def ec53021_2381_1_159 :
    Nat :=
  Nat.mul (nat_lit 196) ec53021_2381_1_154

@[reducible] noncomputable def ec53021_2381_1_160 :
    Nat :=
  ec53021_2381_1_127 ec53021_2381_1_81

@[reducible] noncomputable def ec53021_2381_1_161 :
    Nat :=
  ec53021_2381_1_126 ec53021_2381_1_81

@[reducible] noncomputable def ec53021_2381_1_166 :
    Nat :=
  ec53021_2381_1_126 ec53021_2381_1_87

theorem ec53021_2381_1_169 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec53021_2381_1_100 (ec53021_2381_1_103 P)) (ec53021_2381_1_103 P) Bool.false (nat_lit 1000) (nat_lit 1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_2381_1_100 (ec53021_2381_1_103 P) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))

@[reducible] noncomputable def ec53021_2381_1_170 :
    Nat :=
  ec53021_2381_1_127 ec53021_2381_1_87

@[reducible] noncomputable def ec53021_2381_1_174 :
    Nat :=
  ec53021_2381_1_127 ec53021_2381_1_91

@[reducible] noncomputable def ec53021_2381_1_177 :
    Nat :=
  ec53021_2381_1_126 ec53021_2381_1_91

theorem ec53021_2381_1_178 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_2381_1_30 ec53021_2381_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53021_2381_1_30 ec53021_2381_1_157) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_30 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec53021_2381_1_30 ec53021_2381_1_157

theorem ec53021_2381_1_179 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_2381_1_30 ec53021_2381_1_157 ec53021_2381_1_30 ec53021_2381_1_157 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec53021_2381_1_30 ec53021_2381_1_157

theorem ec53021_2381_1_183 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_2381_1_30 ec53021_2381_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53021_2381_1_30 ec53021_2381_1_157) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_30 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec53021_2381_1_30 ec53021_2381_1_157

@[reducible] noncomputable def ec53021_2381_1_185 :
    Nat :=
  ec53021_2381_1_127 ec53021_2381_1_99

@[reducible] noncomputable def ec53021_2381_1_186 :
    Nat :=
  ec53021_2381_1_126 ec53021_2381_1_99

@[reducible] noncomputable def ec53021_2381_1_189 :
    Nat :=
  ec53021_2381_1_127 ec53021_2381_1_106

@[reducible] noncomputable def ec53021_2381_1_190 :
    Nat :=
  ec53021_2381_1_126 ec53021_2381_1_106

@[reducible] noncomputable def ec53021_2381_1_195 :
    Nat :=
  Nat.mul (nat_lit 3) ec53021_2381_1_190

@[reducible] noncomputable def ec53021_2381_1_198 :
    Nat :=
  Nat.mul (nat_lit 10) ec53021_2381_1_190

@[reducible] noncomputable def ec53021_2381_1_199 :
    Nat :=
  ec53021_2381_1_126 ec53021_2381_1_112

@[reducible] noncomputable def ec53021_2381_1_201 :
    Nat :=
  ec53021_2381_1_127 ec53021_2381_1_112

@[reducible] noncomputable def ec53021_2381_1_206 :
    Nat :=
  ec53021_2381_1_126 ec53021_2381_1_119

@[reducible] noncomputable def ec53021_2381_1_208 :
    Nat :=
  ec53021_2381_1_127 ec53021_2381_1_119

@[reducible] noncomputable def ec53021_2381_1_210 :
    Nat :=
  ec53021_2381_1_127 ec53021_2381_1_120

@[reducible] noncomputable def ec53021_2381_1_211 :
    Nat :=
  ec53021_2381_1_126 ec53021_2381_1_120

@[reducible] noncomputable def ec53021_2381_1_216 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_2381_1_210

@[reducible] noncomputable def ec53021_2381_1_217 :
    Nat :=
  Nat.mul (nat_lit 10) ec53021_2381_1_211

@[reducible] noncomputable def ec53021_2381_1_220 :
    Nat :=
  Nat.mul (nat_lit 3) ec53021_2381_1_211

@[reducible] noncomputable def ec53021_2381_1_228 :
    Nat :=
  Nat.add ec53021_2381_1_130 ec53021_2381_1_134

@[reducible] noncomputable def ec53021_2381_1_231 :
    Nat :=
  ec53021_2381_1_8 ec53021_2381_1_228

@[reducible] noncomputable def ec53021_2381_1_246 :
    Nat :=
  Nat.add ec53021_2381_1_138 ec53021_2381_1_150

@[reducible] noncomputable def ec53021_2381_1_249 :
    Nat :=
  ec53021_2381_1_9 ec53021_2381_1_246

@[reducible] noncomputable def ec53021_2381_1_250 :
    Nat :=
  Nat.add ec53021_2381_1_142 ec53021_2381_1_156

@[reducible] noncomputable def ec53021_2381_1_251 :
    Nat :=
  Nat.add ec53021_2381_1_166 ec53021_2381_1_137

@[reducible] noncomputable def ec53021_2381_1_252 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1023)) ec53021_2381_1_250

theorem ec53021_2381_1_254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec53021_2381_1_21 (ec53021_2381_1_248 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec53021_2381_1_21 (ec53021_2381_1_248 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_21 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4004) ec53021_2381_1_21 (ec53021_2381_1_248 P)

theorem ec53021_2381_1_255 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec53021_2381_1_21 (ec53021_2381_1_248 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec53021_2381_1_21 (ec53021_2381_1_248 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_21 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4004) ec53021_2381_1_21 (ec53021_2381_1_248 P)

@[reducible] noncomputable def ec53021_2381_1_257 :
    Nat :=
  Nat.add ec53021_2381_1_159 ec53021_2381_1_149

theorem ec53021_2381_1_258 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec53021_2381_1_21 (ec53021_2381_1_248 P) ec53021_2381_1_21 (ec53021_2381_1_248 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4004) ec53021_2381_1_21 (ec53021_2381_1_248 P)

@[reducible] noncomputable def ec53021_2381_1_260 :
    Nat :=
  ec53021_2381_1_9 ec53021_2381_1_251

@[reducible] noncomputable def ec53021_2381_1_263 :
    Nat :=
  Nat.add ec53021_2381_1_135 ec53021_2381_1_189

@[reducible] noncomputable def ec53021_2381_1_264 :
    Nat :=
  Nat.add ec53021_2381_1_161 ec53021_2381_1_156

@[reducible] noncomputable def ec53021_2381_1_265 :
    Nat :=
  ec53021_2381_1_9 ec53021_2381_1_257

@[reducible] noncomputable def ec53021_2381_1_268 :
    Nat :=
  ec53021_2381_1_4 ec53021_2381_1_264

@[reducible] noncomputable def ec53021_2381_1_269 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 492287)) ec53021_2381_1_263

@[reducible] noncomputable def ec53021_2381_1_270 :
    Nat :=
  Nat.add ec53021_2381_1_153 ec53021_2381_1_186

@[reducible] noncomputable def ec53021_2381_1_272 :
    Nat :=
  Nat.add ec53021_2381_1_177 ec53021_2381_1_160

@[reducible] noncomputable def ec53021_2381_1_273 :
    Nat :=
  ec53021_2381_1_4 ec53021_2381_1_272

@[reducible] noncomputable def ec53021_2381_1_275 :
    Nat :=
  Nat.add ec53021_2381_1_139 ec53021_2381_1_216

@[reducible] noncomputable def ec53021_2381_1_277 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1922)) ec53021_2381_1_275

@[reducible] noncomputable def ec53021_2381_1_282 :
    Nat :=
  Nat.add ec53021_2381_1_141 ec53021_2381_1_231

@[reducible] noncomputable def ec53021_2381_1_285 :
    Nat :=
  Nat.add ec53021_2381_1_198 ec53021_2381_1_199

@[reducible] noncomputable def ec53021_2381_1_286 :
    Nat :=
  Nat.add ec53021_2381_1_195 ec53021_2381_1_206

@[reducible] noncomputable def ec53021_2381_1_290 :
    Nat :=
  Nat.add ec53021_2381_1_217 ec53021_2381_1_201

@[reducible] noncomputable def ec53021_2381_1_291 :
    Nat :=
  Nat.add ec53021_2381_1_220 ec53021_2381_1_208

@[reducible] noncomputable def ec53021_2381_1_293 :
    Nat :=
  ec53021_2381_1_4 ec53021_2381_1_290

@[reducible] noncomputable def ec53021_2381_1_296 :
    Nat :=
  ec53021_2381_1_9 ec53021_2381_1_291

@[reducible] noncomputable def ec53021_2381_1_311 :
    Nat :=
  Nat.add ec53021_2381_1_270 ec53021_2381_1_170

theorem ec53021_2381_1_312 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_2381_1_30 ec53021_2381_1_157 ec53021_2381_1_5 ec53021_2381_1_68 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec53021_2381_1_30 ec53021_2381_1_157 ec53021_2381_1_5 ec53021_2381_1_118 ec53021_2381_1_68 ec53021_2381_1_179

@[reducible] noncomputable def ec53021_2381_1_314 :
    Nat :=
  ec53021_2381_1_9 ec53021_2381_1_311

@[reducible] noncomputable def ec53021_2381_1_319 :
    Nat :=
  Nat.add ec53021_2381_1_285 ec53021_2381_1_174

@[reducible] noncomputable def ec53021_2381_1_320 :
    Nat :=
  ec53021_2381_1_4 ec53021_2381_1_319

@[reducible] noncomputable def ec53021_2381_1_321 :
    Nat :=
  Nat.add ec53021_2381_1_286 ec53021_2381_1_185

@[reducible] noncomputable def ec53021_2381_1_322 :
    Nat :=
  ec53021_2381_1_9 ec53021_2381_1_321

@[reducible] noncomputable def ec53021_2381_1_323 :
    Nat :=
  Nat.add ec53021_2381_1_249 ec53021_2381_1_265

@[reducible] noncomputable def ec53021_2381_1_334 :
    Nat :=
  Nat.add ec53021_2381_1_277 ec53021_2381_1_268

@[reducible] noncomputable def ec53021_2381_1_336 :
    Nat :=
  Nat.add ec53021_2381_1_260 ec53021_2381_1_282

@[reducible] noncomputable def ec53021_2381_1_341 :
    Nat :=
  Nat.add ec53021_2381_1_252 ec53021_2381_1_314

@[reducible] noncomputable def ec53021_2381_1_342 :
    Nat :=
  Nat.add ec53021_2381_1_293 ec53021_2381_1_296

theorem ec53021_2381_1_343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec53021_2381_1_21 (ec53021_2381_1_248 P) ec53021_2381_1_10 (ec53021_2381_1_191 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4004) ec53021_2381_1_21 (ec53021_2381_1_248 P) ec53021_2381_1_10 (ec53021_2381_1_103 P) (ec53021_2381_1_191 P) (ec53021_2381_1_258 P)

@[reducible] noncomputable def ec53021_2381_1_344 :
    Nat :=
  Nat.add ec53021_2381_1_322 ec53021_2381_1_269

@[reducible] noncomputable def ec53021_2381_1_345 :
    Nat :=
  Nat.add ec53021_2381_1_273 ec53021_2381_1_320

@[reducible] noncomputable def ec53021_2381_1_362 :
    Nat :=
  Nat.add ec53021_2381_1_334 ec53021_2381_1_341

@[reducible] noncomputable def ec53021_2381_1_363 :
    Nat :=
  Nat.add ec53021_2381_1_323 ec53021_2381_1_345

theorem ec53021_2381_1_368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17814448) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17814448) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_123 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P)

theorem ec53021_2381_1_369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17814448) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17814448) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_123 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P)

theorem ec53021_2381_1_371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_2381_1_366 P)

theorem ec53021_2381_1_376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_2381_1_366 P)

@[reducible] noncomputable def ec53021_2381_1_382 :
    Nat :=
  Nat.add ec53021_2381_1_344 ec53021_2381_1_342

@[reducible] noncomputable def ec53021_2381_1_388 :
    Nat :=
  Nat.add ec53021_2381_1_336 ec53021_2381_1_363

@[reducible] noncomputable def ec53021_2381_1_412 :
    Nat :=
  Nat.add ec53021_2381_1_382 ec53021_2381_1_362

theorem ec53021_2381_1_416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2381_1_18 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2381_1_118 (ec53021_2381_1_18 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec53021_2381_1_30 ec53021_2381_1_157 (Nat.add ec53021_2381_1_75 ec53021_2381_1_96) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2381_1_118 (nat_lit 0) (ec53021_2381_1_40 ec53021_2381_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53021_2381_1_182) (ec53021_2381_1_183 ec53021_2381_1_5 ec53021_2381_1_118 ec53021_2381_1_68 ec53021_2381_1_179) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_2381_1_182 ec53021_2381_1_75 ec53021_2381_1_96 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_2381_1_182 ec53021_2381_1_57 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_2381_1_182 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2381_1_32 (nat_lit 0) ec53021_2381_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53021_2381_1_182) (ec53021_2381_1_178 (nat_lit 1) ec53021_2381_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53021_2381_1_312) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_2381_1_182 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec53021_2381_1_32) ec53021_2381_1_118 ec53021_2381_1_59 ec53021_2381_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_2381_1_182 ec53021_2381_1_32 ec53021_2381_1_50 (nat_lit 1000000) (ec53021_2381_1_183 (nat_lit 1) ec53021_2381_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53021_2381_1_312)) (ec53021_2381_1_178 ec53021_2381_1_5 ec53021_2381_1_118 ec53021_2381_1_68 ec53021_2381_1_179) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53021_2381_1_118 ec53021_2381_1_32 Bool.false (nat_lit 1000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53021_2381_1_108))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53021_2381_1_108 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s_lo P))

theorem ec53021_2381_1_417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2381_1_0 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_2381_1_18 P) (ec53021_2381_1_0 P) (ec53021_2381_1_416 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s_hi P)

theorem ec53021_2381_1_419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2381_1_0 P) ec53021_2381_1_22) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2381_1_84 P).1 (ec53021_2381_1_417 P)

variable {P} (r : Plan P)

namespace Plan

theorem ec53021_3195_1_14 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.hub P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.hub_lo P r

theorem ec53021_3195_1_74 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_9 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_9 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_9 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_9 P) → @LE.le.{0} Real Real.instLE (ec53021_3195_1_9 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53021_3195_1_9 P)

@[reducible] noncomputable def ec53021_3195_1_102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_65

@[reducible] noncomputable def ec53021_3195_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_94

@[reducible] noncomputable def ec53021_3195_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_100

@[reducible] noncomputable def ec53021_3195_1_107 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_89

@[reducible] noncomputable def ec53021_3195_1_108 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_89

@[reducible] noncomputable def ec53021_3195_1_111 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_100

@[reducible] noncomputable def ec53021_3195_1_112 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_65

@[reducible] noncomputable def ec53021_3195_1_114 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_62

@[reducible] noncomputable def ec53021_3195_1_115 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_77

@[reducible] noncomputable def ec53021_3195_1_118 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_94

@[reducible] noncomputable def ec53021_3195_1_119 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_62

@[reducible] noncomputable def ec53021_3195_1_121 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_77

@[reducible] noncomputable def ec53021_3195_1_128 :
    Nat :=
  ec53021_3195_1_102 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_131 :
    Nat :=
  ec53021_3195_1_119 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_134 :
    Nat :=
  ec53021_3195_1_121 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_136 :
    Nat :=
  ec53021_3195_1_105 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_137 :
    Nat :=
  ec53021_3195_1_115 (nat_lit 1)

theorem ec53021_3195_1_145 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_3195_1_109 P r) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_109 P r) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53021_3195_1_109 P r)

@[reducible] noncomputable def ec53021_3195_1_149 :
    Nat :=
  ec53021_3195_1_107 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_160 :
    Nat :=
  ec53021_3195_1_112 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_162 :
    Nat :=
  ec53021_3195_1_114 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_164 :
    Nat :=
  ec53021_3195_1_103 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_165 :
    Nat :=
  ec53021_3195_1_118 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_166 :
    Nat :=
  ec53021_3195_1_108 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_169 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_151

@[reducible] noncomputable def ec53021_3195_1_170 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_146

@[reducible] noncomputable def ec53021_3195_1_174 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_125

@[reducible] noncomputable def ec53021_3195_1_176 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_125

@[reducible] noncomputable def ec53021_3195_1_178 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_159

@[reducible] noncomputable def ec53021_3195_1_179 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_129

@[reducible] noncomputable def ec53021_3195_1_181 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_146

@[reducible] noncomputable def ec53021_3195_1_184 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_168

@[reducible] noncomputable def ec53021_3195_1_185 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_161

@[reducible] noncomputable def ec53021_3195_1_189 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_157

@[reducible] noncomputable def ec53021_3195_1_190 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_129

@[reducible] noncomputable def ec53021_3195_1_195 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_157

@[reducible] noncomputable def ec53021_3195_1_197 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_126

@[reducible] noncomputable def ec53021_3195_1_200 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_161

@[reducible] noncomputable def ec53021_3195_1_202 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_126

@[reducible] noncomputable def ec53021_3195_1_204 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_168

@[reducible] noncomputable def ec53021_3195_1_205 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_159

@[reducible] noncomputable def ec53021_3195_1_207 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_151

@[reducible] noncomputable def ec53021_3195_1_212 :
    Nat :=
  ec53021_3195_1_107 ec53021_3195_1_41

@[reducible] noncomputable def ec53021_3195_1_215 :
    Nat :=
  ec53021_3195_1_205 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_216 :
    Nat :=
  Nat.mul (nat_lit 8860928) ec53021_3195_1_160

@[reducible] noncomputable def ec53021_3195_1_217 :
    Nat :=
  ec53021_3195_1_115 ec53021_3195_1_26

@[reducible] noncomputable def ec53021_3195_1_218 :
    Nat :=
  ec53021_3195_1_181 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_219 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3195_1_162

@[reducible] noncomputable def ec53021_3195_1_220 :
    Nat :=
  ec53021_3195_1_200 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_221 :
    Nat :=
  ec53021_3195_1_112 ec53021_3195_1_37

@[reducible] noncomputable def ec53021_3195_1_222 :
    Nat :=
  ec53021_3195_1_111 ec53021_3195_1_5

@[reducible] noncomputable def ec53021_3195_1_223 :
    Nat :=
  ec53021_3195_1_176 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_224 :
    Nat :=
  ec53021_3195_1_184 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_225 :
    Nat :=
  ec53021_3195_1_169 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_226 :
    Nat :=
  ec53021_3195_1_114 ec53021_3195_1_2

@[reducible] noncomputable def ec53021_3195_1_227 :
    Nat :=
  ec53021_3195_1_207 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_232 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3195_1_137

@[reducible] noncomputable def ec53021_3195_1_233 :
    Nat :=
  ec53021_3195_1_179 (nat_lit 1)

theorem ec53021_3195_1_234 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53021_3195_1_161), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 s ec53021_3195_1_161 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec53021_3195_1_161

@[reducible] noncomputable def ec53021_3195_1_235 :
    Nat :=
  ec53021_3195_1_190 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_236 :
    Nat :=
  ec53021_3195_1_202 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_240 :
    Nat :=
  ec53021_3195_1_197 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_242 :
    Nat :=
  Nat.mul (nat_lit 189033728) ec53021_3195_1_149

@[reducible] noncomputable def ec53021_3195_1_243 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec53021_3195_1_134

@[reducible] noncomputable def ec53021_3195_1_245 :
    Nat :=
  ec53021_3195_1_108 ec53021_3195_1_41

@[reducible] noncomputable def ec53021_3195_1_247 :
    Nat :=
  Nat.mul (nat_lit 70) ec53021_3195_1_164

@[reducible] noncomputable def ec53021_3195_1_249 :
    Nat :=
  ec53021_3195_1_189 (nat_lit 1)

theorem ec53021_3195_1_250 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53021_3195_1_161) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3195_1_161 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3195_1_161 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec53021_3195_1_161 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3195_1_161 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec53021_3195_1_161

theorem ec53021_3195_1_251 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53021_3195_1_161) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3195_1_161 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_161 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec53021_3195_1_161

@[reducible] noncomputable def ec53021_3195_1_253 :
    Nat :=
  ec53021_3195_1_102 ec53021_3195_1_37

@[reducible] noncomputable def ec53021_3195_1_254 :
    Nat :=
  ec53021_3195_1_178 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_255 :
    Nat :=
  Nat.mul (nat_lit 64) ec53021_3195_1_131

theorem ec53021_3195_1_256 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53021_3195_1_161) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3195_1_161 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_161 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec53021_3195_1_161

@[reducible] noncomputable def ec53021_3195_1_257 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3195_1_128

@[reducible] noncomputable def ec53021_3195_1_259 :
    Nat :=
  ec53021_3195_1_174 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_261 :
    Nat :=
  ec53021_3195_1_170 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_263 :
    Nat :=
  ec53021_3195_1_195 (nat_lit 1)

theorem ec53021_3195_1_265 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53021_3195_1_161) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec53021_3195_1_161

@[reducible] noncomputable def ec53021_3195_1_266 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3195_1_166

@[reducible] noncomputable def ec53021_3195_1_269 :
    Nat :=
  ec53021_3195_1_118 ec53021_3195_1_47

@[reducible] noncomputable def ec53021_3195_1_271 :
    Nat :=
  ec53021_3195_1_185 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_272 :
    Nat :=
  ec53021_3195_1_105 ec53021_3195_1_5

@[reducible] noncomputable def ec53021_3195_1_273 :
    Nat :=
  ec53021_3195_1_103 ec53021_3195_1_47

@[reducible] noncomputable def ec53021_3195_1_274 :
    Nat :=
  ec53021_3195_1_204 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_278 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_270

@[reducible] noncomputable def ec53021_3195_1_279 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_270

@[reducible] noncomputable def ec53021_3195_1_289 :
    Nat :=
  ec53021_3195_1_174 ec53021_3195_1_36

@[reducible] noncomputable def ec53021_3195_1_292 :
    Nat :=
  ec53021_3195_1_278 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_302 :
    Nat :=
  ec53021_3195_1_197 ec53021_3195_1_32

@[reducible] noncomputable def ec53021_3195_1_306 :
    Nat :=
  ec53021_3195_1_179 ec53021_3195_1_48

@[reducible] noncomputable def ec53021_3195_1_307 :
    Nat :=
  Nat.mul (nat_lit 38709) ec53021_3195_1_236

@[reducible] noncomputable def ec53021_3195_1_309 :
    Nat :=
  ec53021_3195_1_184 ec53021_3195_1_24

@[reducible] noncomputable def ec53021_3195_1_310 :
    Nat :=
  Nat.mul (nat_lit 38709) ec53021_3195_1_274

@[reducible] noncomputable def ec53021_3195_1_314 :
    Nat :=
  ec53021_3195_1_207 ec53021_3195_1_39

@[reducible] noncomputable def ec53021_3195_1_315 :
    Nat :=
  Nat.mul (nat_lit 8860928) ec53021_3195_1_218

@[reducible] noncomputable def ec53021_3195_1_319 :
    Nat :=
  Nat.mul (nat_lit 3519) ec53021_3195_1_271

@[reducible] noncomputable def ec53021_3195_1_320 :
    Nat :=
  ec53021_3195_1_181 ec53021_3195_1_28

@[reducible] noncomputable def ec53021_3195_1_321 :
    Nat :=
  ec53021_3195_1_190 ec53021_3195_1_48

@[reducible] noncomputable def ec53021_3195_1_324 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53021_3195_1_224

@[reducible] noncomputable def ec53021_3195_1_327 :
    Nat :=
  Nat.mul (nat_lit 20493) ec53021_3195_1_254

@[reducible] noncomputable def ec53021_3195_1_328 :
    Nat :=
  ec53021_3195_1_200 ec53021_3195_1_43

@[reducible] noncomputable def ec53021_3195_1_332 :
    Nat :=
  Nat.mul (nat_lit 3519) ec53021_3195_1_235

@[reducible] noncomputable def ec53021_3195_1_335 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3195_1_269

@[reducible] noncomputable def ec53021_3195_1_339 :
    Nat :=
  Nat.mul (nat_lit 3519) ec53021_3195_1_225

@[reducible] noncomputable def ec53021_3195_1_340 :
    Nat :=
  Nat.mul (nat_lit 3519) ec53021_3195_1_220

@[reducible] noncomputable def ec53021_3195_1_343 :
    Nat :=
  ec53021_3195_1_195 ec53021_3195_1_18

@[reducible] noncomputable def ec53021_3195_1_348 :
    Nat :=
  ec53021_3195_1_202 ec53021_3195_1_32

@[reducible] noncomputable def ec53021_3195_1_349 :
    Nat :=
  ec53021_3195_1_205 ec53021_3195_1_40

@[reducible] noncomputable def ec53021_3195_1_350 :
    Nat :=
  Nat.mul (nat_lit 69) ec53021_3195_1_259

@[reducible] noncomputable def ec53021_3195_1_352 :
    Nat :=
  Nat.mul (nat_lit 69) ec53021_3195_1_249

@[reducible] noncomputable def ec53021_3195_1_355 :
    Nat :=
  ec53021_3195_1_185 ec53021_3195_1_43

@[reducible] noncomputable def ec53021_3195_1_356 :
    Nat :=
  ec53021_3195_1_178 ec53021_3195_1_40

@[reducible] noncomputable def ec53021_3195_1_358 :
    Nat :=
  ec53021_3195_1_176 ec53021_3195_1_36

@[reducible] noncomputable def ec53021_3195_1_359 :
    Nat :=
  ec53021_3195_1_279 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_364 :
    Nat :=
  Nat.mul (nat_lit 8860928) ec53021_3195_1_261

@[reducible] noncomputable def ec53021_3195_1_367 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3195_1_222

@[reducible] noncomputable def ec53021_3195_1_368 :
    Nat :=
  ec53021_3195_1_189 ec53021_3195_1_18

@[reducible] noncomputable def ec53021_3195_1_370 :
    Nat :=
  ec53021_3195_1_169 ec53021_3195_1_39

@[reducible] noncomputable def ec53021_3195_1_373 :
    Nat → Nat :=
  Nat.add ec53021_3195_1_340

@[reducible] noncomputable def ec53021_3195_1_375 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8860927)) ec53021_3195_1_257

@[reducible] noncomputable def ec53021_3195_1_376 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec53021_3195_1_219

@[reducible] noncomputable def ec53021_3195_1_377 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec53021_3195_1_232

@[reducible] noncomputable def ec53021_3195_1_380 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 189033727)) ec53021_3195_1_266

@[reducible] noncomputable def ec53021_3195_1_383 :
    Nat :=
  ec53021_3195_1_179 ec53021_3195_1_83

@[reducible] noncomputable def ec53021_3195_1_389 :
    Nat :=
  ec53021_3195_1_181 ec53021_3195_1_69

@[reducible] noncomputable def ec53021_3195_1_390 :
    Nat :=
  ec53021_3195_1_189 ec53021_3195_1_58

@[reducible] noncomputable def ec53021_3195_1_393 :
    Nat :=
  ec53021_3195_1_178 ec53021_3195_1_85

@[reducible] noncomputable def ec53021_3195_1_398 :
    Nat :=
  ec53021_3195_1_190 ec53021_3195_1_83

@[reducible] noncomputable def ec53021_3195_1_400 :
    Nat :=
  ec53021_3195_1_278 ec53021_3195_1_21

@[reducible] noncomputable def ec53021_3195_1_402 :
    Nat :=
  Nat.mul (nat_lit 61479) ec53021_3195_1_359

@[reducible] noncomputable def ec53021_3195_1_405 :
    Nat :=
  ec53021_3195_1_184 ec53021_3195_1_67

@[reducible] noncomputable def ec53021_3195_1_406 :
    Nat :=
  ec53021_3195_1_202 ec53021_3195_1_87

@[reducible] noncomputable def ec53021_3195_1_407 :
    Nat :=
  ec53021_3195_1_170 ec53021_3195_1_69

@[reducible] noncomputable def ec53021_3195_1_408 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3195_1_355

@[reducible] noncomputable def ec53021_3195_1_409 :
    Nat :=
  ec53021_3195_1_195 ec53021_3195_1_58

@[reducible] noncomputable def ec53021_3195_1_411 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3195_1_343

@[reducible] noncomputable def ec53021_3195_1_413 :
    Nat :=
  ec53021_3195_1_185 ec53021_3195_1_79

@[reducible] noncomputable def ec53021_3195_1_414 :
    Nat :=
  ec53021_3195_1_200 ec53021_3195_1_79

@[reducible] noncomputable def ec53021_3195_1_418 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3195_1_358

@[reducible] noncomputable def ec53021_3195_1_420 :
    Nat :=
  ec53021_3195_1_205 ec53021_3195_1_85

@[reducible] noncomputable def ec53021_3195_1_422 :
    Nat :=
  ec53021_3195_1_197 ec53021_3195_1_87

@[reducible] noncomputable def ec53021_3195_1_423 :
    Nat :=
  Nat.mul (nat_lit 594) ec53021_3195_1_368

@[reducible] noncomputable def ec53021_3195_1_427 :
    Nat :=
  ec53021_3195_1_174 ec53021_3195_1_82

theorem ec53021_3195_1_429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_9 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) ec53021_3195_1_59)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_9 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) ec53021_3195_1_59)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) ec53021_3195_1_59)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_3195_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_9 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_9 P) → @LE.le.{0} Real Real.instLE (ec53021_3195_1_9 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) ec53021_3195_1_59) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_74 P ec53021_3195_1_59 (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec53021_3195_1_430 :
    Nat :=
  ec53021_3195_1_176 ec53021_3195_1_82

@[reducible] noncomputable def ec53021_3195_1_432 :
    Nat :=
  ec53021_3195_1_279 ec53021_3195_1_21

@[reducible] noncomputable def ec53021_3195_1_435 :
    Nat :=
  ec53021_3195_1_204 ec53021_3195_1_67

@[reducible] noncomputable def ec53021_3195_1_439 :
    Nat :=
  ec53021_3195_1_207 ec53021_3195_1_73

@[reducible] noncomputable def ec53021_3195_1_444 :
    Nat :=
  Nat.mul (nat_lit 69) ec53021_3195_1_359

@[reducible] noncomputable def ec53021_3195_1_445 :
    Nat :=
  ec53021_3195_1_169 ec53021_3195_1_73

theorem ec53021_3195_1_446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_9 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) ec53021_3195_1_59)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) ec53021_3195_1_59)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_3195_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_9 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_9 P) → @LE.le.{0} Real Real.instLE (ec53021_3195_1_9 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) ec53021_3195_1_59) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3195_1_429 P).2

theorem ec53021_3195_1_447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_9 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) ec53021_3195_1_99)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) ec53021_3195_1_99)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_3195_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_9 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_9 P) → @LE.le.{0} Real Real.instLE (ec53021_3195_1_9 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) ec53021_3195_1_99) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3195_1_74 P ec53021_3195_1_99 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec53021_3195_1_448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_9 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) ec53021_3195_1_98)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) ec53021_3195_1_98)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_3195_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_9 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_9 P) → @LE.le.{0} Real Real.instLE (ec53021_3195_1_9 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) ec53021_3195_1_98) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3195_1_74 P ec53021_3195_1_98 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec53021_3195_1_449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_9 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) ec53021_3195_1_93)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) ec53021_3195_1_93)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_3195_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_9 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_9 P) → @LE.le.{0} Real Real.instLE (ec53021_3195_1_9 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) ec53021_3195_1_93) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3195_1_74 P ec53021_3195_1_93 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec53021_3195_1_450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) ec53021_3195_1_59)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_3195_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_9 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3195_1_446 P).2.1

theorem ec53021_3195_1_451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3195_1_9 P) ec53021_3195_1_99)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_3195_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_9 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3195_1_447 P).2.1

@[reducible] noncomputable def ec53021_3195_1_453 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3195_1_413

@[reducible] noncomputable def ec53021_3195_1_456 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3195_1_409

@[reducible] noncomputable def ec53021_3195_1_458 :
    Nat :=
  ec53021_3195_1_278 ec53021_3195_1_63

@[reducible] noncomputable def ec53021_3195_1_460 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53021_3195_1_435

@[reducible] noncomputable def ec53021_3195_1_461 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3195_1_383

@[reducible] noncomputable def ec53021_3195_1_463 :
    Nat :=
  Nat.mul (nat_lit 11) ec53021_3195_1_398

@[reducible] noncomputable def ec53021_3195_1_467 :
    Nat :=
  Nat.mul (nat_lit 12800) ec53021_3195_1_420

@[reducible] noncomputable def ec53021_3195_1_468 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3195_1_439

@[reducible] noncomputable def ec53021_3195_1_471 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3195_1_414

@[reducible] noncomputable def ec53021_3195_1_472 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3195_1_422

@[reducible] noncomputable def ec53021_3195_1_477 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_3195_1_393

@[reducible] noncomputable def ec53021_3195_1_480 :
    Nat :=
  Nat.mul (nat_lit 200) ec53021_3195_1_445

@[reducible] noncomputable def ec53021_3195_1_483 :
    Nat :=
  ec53021_3195_1_279 ec53021_3195_1_63

@[reducible] noncomputable def ec53021_3195_1_484 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3195_1_405

@[reducible] noncomputable def ec53021_3195_1_499 :
    Nat :=
  ec53021_3195_1_279 ec53021_3195_1_152

@[reducible] noncomputable def ec53021_3195_1_500 :
    Nat :=
  Nat.add ec53021_3195_1_136 ec53021_3195_1_272

@[reducible] noncomputable def ec53021_3195_1_501 :
    Nat :=
  Nat.mul (nat_lit 6400) ec53021_3195_1_458

@[reducible] noncomputable def ec53021_3195_1_502 :
    Nat :=
  ec53021_3195_1_278 ec53021_3195_1_152

@[reducible] noncomputable def ec53021_3195_1_515 :
    Nat :=
  Nat.add ec53021_3195_1_221 ec53021_3195_1_216

@[reducible] noncomputable def ec53021_3195_1_522 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3195_1_502

@[reducible] noncomputable def ec53021_3195_1_523 :
    Nat :=
  Nat.add ec53021_3195_1_255 ec53021_3195_1_226

@[reducible] noncomputable def ec53021_3195_1_525 :
    Nat :=
  Nat.add ec53021_3195_1_243 ec53021_3195_1_217

@[reducible] noncomputable def ec53021_3195_1_529 :
    Nat :=
  Nat.add ec53021_3195_1_212 ec53021_3195_1_242

@[reducible] noncomputable def ec53021_3195_1_534 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_3195_1_499

theorem ec53021_3195_1_542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@Neg.neg.{0} Real Real.instNeg (ec53021_3195_1_536 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_536 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec53021_3195_1_536 P)

theorem ec53021_3195_1_543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@Neg.neg.{0} Real Real.instNeg (ec53021_3195_1_541 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_541 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec53021_3195_1_541 P)

theorem ec53021_3195_1_559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_3195_1_535 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_535 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53021_3195_1_535 P)

theorem ec53021_3195_1_562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Neg.neg.{0} Real Real.instNeg (ec53021_3195_1_541 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_541 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg Bool.false (ec53021_3195_1_541 P)

@[reducible] noncomputable def ec53021_3195_1_588 :
    Nat :=
  Nat.add ec53021_3195_1_309 ec53021_3195_1_324

theorem ec53021_3195_1_598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec53021_3195_1_575 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53021_3195_1_575 P))) (ec53021_3195_1_575 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53021_3195_1_575 P)

theorem ec53021_3195_1_599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_3195_1_579 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_579 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53021_3195_1_579 P)

theorem ec53021_3195_1_603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53021_3195_1_575 P))) (ec53021_3195_1_575 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3195_1_598 P).2

theorem ec53021_3195_1_604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec53021_3195_1_575 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3195_1_598 P).1

@[reducible] noncomputable def ec53021_3195_1_605 :
    Nat :=
  Nat.add ec53021_3195_1_328 ec53021_3195_1_413

@[reducible] noncomputable def ec53021_3195_1_606 :
    Nat :=
  Nat.add ec53021_3195_1_352 ec53021_3195_1_411

@[reducible] noncomputable def ec53021_3195_1_607 :
    Nat :=
  Nat.add ec53021_3195_1_350 ec53021_3195_1_418

@[reducible] noncomputable def ec53021_3195_1_609 :
    Nat :=
  Nat.add ec53021_3195_1_414 ec53021_3195_1_355

@[reducible] noncomputable def ec53021_3195_1_614 :
    Nat :=
  Nat.add ec53021_3195_1_315 ec53021_3195_1_407

@[reducible] noncomputable def ec53021_3195_1_616 :
    Nat :=
  Nat.add ec53021_3195_1_406 ec53021_3195_1_302

@[reducible] noncomputable def ec53021_3195_1_624 :
    Nat :=
  Nat.add ec53021_3195_1_289 ec53021_3195_1_430

@[reducible] noncomputable def ec53021_3195_1_626 :
    Nat :=
  Nat.add ec53021_3195_1_320 ec53021_3195_1_389

@[reducible] noncomputable def ec53021_3195_1_630 :
    Nat :=
  ec53021_3195_1_373 ec53021_3195_1_408

@[reducible] noncomputable def ec53021_3195_1_639 :
    Nat :=
  Nat.add ec53021_3195_1_327 ec53021_3195_1_467

@[reducible] noncomputable def ec53021_3195_1_644 :
    Nat :=
  Nat.add ec53021_3195_1_463 ec53021_3195_1_306

@[reducible] noncomputable def ec53021_3195_1_645 :
    Nat :=
  Nat.add ec53021_3195_1_477 ec53021_3195_1_349

@[reducible] noncomputable def ec53021_3195_1_648 :
    Nat :=
  Nat.add ec53021_3195_1_310 ec53021_3195_1_484

@[reducible] noncomputable def ec53021_3195_1_649 :
    Nat :=
  Nat.add ec53021_3195_1_339 ec53021_3195_1_468

@[reducible] noncomputable def ec53021_3195_1_659 :
    Nat :=
  Nat.add ec53021_3195_1_332 ec53021_3195_1_461

@[reducible] noncomputable def ec53021_3195_1_661 :
    Nat :=
  Nat.add ec53021_3195_1_480 ec53021_3195_1_314

@[reducible] noncomputable def ec53021_3195_1_662 :
    Nat :=
  ec53021_3195_1_373 ec53021_3195_1_453

theorem ec53021_3195_1_667 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec53021_3195_1_561) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53021_3195_1_561 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s_lo P)

@[reducible] noncomputable def ec53021_3195_1_668 :
    Nat :=
  Nat.add ec53021_3195_1_307 ec53021_3195_1_472

@[reducible] noncomputable def ec53021_3195_1_672 :
    Nat :=
  ec53021_3195_1_23 ec53021_3195_1_605

@[reducible] noncomputable def ec53021_3195_1_673 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec53021_3195_1_606

@[reducible] noncomputable def ec53021_3195_1_674 :
    Nat :=
  ec53021_3195_1_23 ec53021_3195_1_616

@[reducible] noncomputable def ec53021_3195_1_678 :
    Nat :=
  ec53021_3195_1_23 ec53021_3195_1_609

@[reducible] noncomputable def ec53021_3195_1_680 :
    Nat :=
  ec53021_3195_1_6 ec53021_3195_1_624

@[reducible] noncomputable def ec53021_3195_1_693 :
    Nat :=
  Nat.add ec53021_3195_1_423 ec53021_3195_1_456

@[reducible] noncomputable def ec53021_3195_1_704 :
    Nat :=
  ec53021_3195_1_30 ec53021_3195_1_645

@[reducible] noncomputable def ec53021_3195_1_705 :
    Nat :=
  ec53021_3195_1_25 ec53021_3195_1_648

@[reducible] noncomputable def ec53021_3195_1_706 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 10)) ec53021_3195_1_659

@[reducible] noncomputable def ec53021_3195_1_707 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec53021_3195_1_639

theorem ec53021_3195_1_708 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec53021_3195_1_532 (ec53021_3195_1_91 P)) (ec53021_3195_1_91 P) Bool.false (nat_lit 64) (nat_lit 1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_3195_1_532 (ec53021_3195_1_91 P) Bool.false (nat_lit 64) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 64))

@[reducible] noncomputable def ec53021_3195_1_709 :
    Nat :=
  ec53021_3195_1_52 ec53021_3195_1_649

@[reducible] noncomputable def ec53021_3195_1_713 :
    Nat :=
  ec53021_3195_1_23 ec53021_3195_1_644

@[reducible] noncomputable def ec53021_3195_1_714 :
    Nat :=
  ec53021_3195_1_23 ec53021_3195_1_661

@[reducible] noncomputable def ec53021_3195_1_730 :
    Nat :=
  Nat.add ec53021_3195_1_402 ec53021_3195_1_501

@[reducible] noncomputable def ec53021_3195_1_745 :
    Nat :=
  ec53021_3195_1_6 ec53021_3195_1_693

@[reducible] noncomputable def ec53021_3195_1_748 :
    Nat :=
  Nat.add ec53021_3195_1_444 ec53021_3195_1_522

theorem ec53021_3195_1_761 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec53021_3195_1_738 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_738 P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_738 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec53021_3195_1_738 P))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3195_1_738 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec53021_3195_1_738 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_738 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec53021_3195_1_738 P))) (@LE.le.{0} Real Real.instLE (ec53021_3195_1_738 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec53021_3195_1_738 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec53021_3195_1_738 P)

@[reducible] noncomputable def ec53021_3195_1_779 :
    Nat :=
  ec53021_3195_1_6 ec53021_3195_1_730

theorem ec53021_3195_1_791 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_3195_1_778 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_778 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53021_3195_1_778 P)

@[reducible] noncomputable def ec53021_3195_1_800 :
    Nat :=
  Nat.add ec53021_3195_1_534 ec53021_3195_1_483

@[reducible] noncomputable def ec53021_3195_1_811 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec53021_3195_1_748

theorem ec53021_3195_1_856 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_778 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_50 P r) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_778 P) (ec53021_3195_1_50 P r))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_778 P) → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_50 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_778 P) (ec53021_3195_1_50 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3195_1_778 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_50 P r) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_778 P) (ec53021_3195_1_50 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3195_1_778 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_50 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_778 P) (ec53021_3195_1_50 P r))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_778 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_50 P r) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_778 P) (ec53021_3195_1_50 P r))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_778 P) → @LE.le.{0} Real Real.instLE (ec53021_3195_1_50 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_778 P) (ec53021_3195_1_50 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3195_1_778 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_50 P r) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_778 P) (ec53021_3195_1_50 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3195_1_778 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec53021_3195_1_50 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_778 P) (ec53021_3195_1_50 P r))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_778 P) → @LE.le.{0} Real Real.instLE (ec53021_3195_1_778 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_778 P) (ec53021_3195_1_50 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_50 P r) → @LE.le.{0} Real Real.instLE (ec53021_3195_1_50 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_778 P) (ec53021_3195_1_50 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_778 P) (ec53021_3195_1_50 P r)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_778 P) (ec53021_3195_1_50 P r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_778 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_50 P r)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_778 P) (ec53021_3195_1_50 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_778 P) (ec53021_3195_1_50 P r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_778 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_50 P r)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53021_3195_1_778 P) (ec53021_3195_1_50 P r)

@[reducible] noncomputable def ec53021_3195_1_861 :
    Nat :=
  Nat.add ec53021_3195_1_460 ec53021_3195_1_588

theorem ec53021_3195_1_862 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53021_3195_1_159 ec53021_3195_1_721 ec53021_3195_1_159 ec53021_3195_1_721 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec53021_3195_1_159 ec53021_3195_1_721

theorem ec53021_3195_1_863 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53021_3195_1_159 ec53021_3195_1_721 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec53021_3195_1_159 ec53021_3195_1_721) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_159 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec53021_3195_1_159 ec53021_3195_1_721

theorem ec53021_3195_1_865 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53021_3195_1_159 ec53021_3195_1_721 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec53021_3195_1_159 ec53021_3195_1_721) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_159 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec53021_3195_1_159 ec53021_3195_1_721

theorem ec53021_3195_1_866 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53021_3195_1_159 ec53021_3195_1_721 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53021_3195_1_159 ec53021_3195_1_721 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec53021_3195_1_159 ec53021_3195_1_721

theorem ec53021_3195_1_868 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3195_1_864 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3195_1_864 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_3195_1_864

theorem ec53021_3195_1_874 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_864 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_864 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53021_3195_1_864

theorem ec53021_3195_1_877 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_864 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_864 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_3195_1_864

theorem ec53021_3195_1_894 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_535 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_541 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_535 P) (ec53021_3195_1_541 P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_535 P) → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_541 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_535 P) (ec53021_3195_1_541 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3195_1_535 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_541 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_535 P) (ec53021_3195_1_541 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3195_1_535 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_541 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_535 P) (ec53021_3195_1_541 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_535 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_541 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_535 P) (ec53021_3195_1_541 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_535 P) → @LE.le.{0} Real Real.instLE (ec53021_3195_1_541 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_535 P) (ec53021_3195_1_541 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3195_1_535 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_541 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_535 P) (ec53021_3195_1_541 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3195_1_535 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec53021_3195_1_541 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_535 P) (ec53021_3195_1_541 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_535 P) → @LE.le.{0} Real Real.instLE (ec53021_3195_1_535 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_535 P) (ec53021_3195_1_541 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_541 P) → @LE.le.{0} Real Real.instLE (ec53021_3195_1_541 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_535 P) (ec53021_3195_1_541 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_535 P) (ec53021_3195_1_541 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_535 P) (ec53021_3195_1_541 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_535 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_541 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_535 P) (ec53021_3195_1_541 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_535 P) (ec53021_3195_1_541 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_535 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_541 P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53021_3195_1_535 P) (ec53021_3195_1_541 P)

@[reducible] noncomputable def ec53021_3195_1_896 :
    Nat :=
  ec53021_3195_1_23 ec53021_3195_1_861

theorem ec53021_3195_1_911 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53021_3195_1_94 ec53021_3195_1_833 ec53021_3195_1_94 ec53021_3195_1_833 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec53021_3195_1_94 ec53021_3195_1_833

theorem ec53021_3195_1_912 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 (ec53021_3195_1_807 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3195_1_161 (ec53021_3195_1_807 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_161 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_256 (ec53021_3195_1_807 P)

theorem ec53021_3195_1_913 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 (ec53021_3195_1_807 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3195_1_161 (ec53021_3195_1_807 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_161 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_251 (ec53021_3195_1_807 P)

theorem ec53021_3195_1_914 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53021_3195_1_94 ec53021_3195_1_833 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53021_3195_1_94 ec53021_3195_1_833) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_94 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec53021_3195_1_94 ec53021_3195_1_833

theorem ec53021_3195_1_915 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53021_3195_1_94 ec53021_3195_1_833 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53021_3195_1_94 ec53021_3195_1_833) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_94 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec53021_3195_1_94 ec53021_3195_1_833

theorem ec53021_3195_1_916 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 (ec53021_3195_1_807 P) ec53021_3195_1_161 (ec53021_3195_1_807 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_234 (ec53021_3195_1_807 P)

theorem ec53021_3195_1_918 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 (ec53021_3195_1_807 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 (ec53021_3195_1_807 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_265 (ec53021_3195_1_807 P)

theorem ec53021_3195_1_922 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_919 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_919 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53021_3195_1_919

theorem ec53021_3195_1_934 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_910 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_910 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_910 P)

theorem ec53021_3195_1_936 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_919 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_919 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_3195_1_919

theorem ec53021_3195_1_940 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_910 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_910 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3195_1_910 P)

theorem ec53021_3195_1_942 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35443716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35443716) ec53021_3195_1_65 (ec53021_3195_1_852 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35443716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35443716) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35443716) ec53021_3195_1_65 (ec53021_3195_1_852 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_65 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 35443716) ec53021_3195_1_65 (ec53021_3195_1_852 P)

theorem ec53021_3195_1_944 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35443716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35443716) ec53021_3195_1_65 (ec53021_3195_1_852 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35443716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35443716) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35443716) ec53021_3195_1_65 (ec53021_3195_1_852 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_65 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 35443716) ec53021_3195_1_65 (ec53021_3195_1_852 P)

theorem ec53021_3195_1_946 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (ec53021_3195_1_579 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_535 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_579 P) (ec53021_3195_1_535 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3195_1_579 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_535 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_579 P) (ec53021_3195_1_535 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_579 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_535 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_579 P) (ec53021_3195_1_535 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_579 P) → @LE.le.{0} Real Real.instLE (ec53021_3195_1_535 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_579 P) (ec53021_3195_1_535 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3195_1_579 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_535 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_579 P) (ec53021_3195_1_535 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3195_1_579 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec53021_3195_1_535 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_579 P) (ec53021_3195_1_535 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_579 P) → @LE.le.{0} Real Real.instLE (ec53021_3195_1_579 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_579 P) (ec53021_3195_1_535 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3195_1_535 P) → @LE.le.{0} Real Real.instLE (ec53021_3195_1_535 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_579 P) (ec53021_3195_1_535 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_579 P) (ec53021_3195_1_535 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_579 P) (ec53021_3195_1_535 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_579 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_535 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_579 P) (ec53021_3195_1_535 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3195_1_579 P) (ec53021_3195_1_535 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_579 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3195_1_535 P)))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53021_3195_1_579 P) (ec53021_3195_1_535 P)).2.2

theorem ec53021_3195_1_948 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35443716) ec53021_3195_1_65 (ec53021_3195_1_852 P) ec53021_3195_1_65 (ec53021_3195_1_852 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 35443716) ec53021_3195_1_65 (ec53021_3195_1_852 P)

theorem ec53021_3195_1_958 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_941 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_941 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_941 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_941 P)

theorem ec53021_3195_1_959 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec53021_3195_1_949 P r))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53021_3195_1_949 P r))) (ec53021_3195_1_949 P r)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53021_3195_1_949 P r)

theorem ec53021_3195_1_965 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec53021_3195_1_949 P r)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ (ec53021_3195_1_959 P r).1

theorem ec53021_3195_1_968 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_3195_1_77 ec53021_3195_1_871 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53021_3195_1_77 ec53021_3195_1_871) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec53021_3195_1_77 ec53021_3195_1_871

theorem ec53021_3195_1_969 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_3195_1_77 ec53021_3195_1_871 ec53021_3195_1_77 ec53021_3195_1_871 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec53021_3195_1_77 ec53021_3195_1_871

theorem ec53021_3195_1_970 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_3195_1_77 ec53021_3195_1_871 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53021_3195_1_77 ec53021_3195_1_871) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec53021_3195_1_77 ec53021_3195_1_871

@[reducible] noncomputable def ec53021_3195_1_977 :
    Nat :=
  Nat.add ec53021_3195_1_800 ec53021_3195_1_400

theorem ec53021_3195_1_1001 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec53021_3195_1_996 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53021_3195_1_996 P))) (ec53021_3195_1_996 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53021_3195_1_996 P)

theorem ec53021_3195_1_1010 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53021_3195_1_996 P))) (ec53021_3195_1_996 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3195_1_1001 P).2

theorem ec53021_3195_1_1011 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec53021_3195_1_996 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3195_1_1001 P).1

theorem ec53021_3195_1_1012 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (b : Real), (@LE.le.{0} Real Real.instLE (ec53021_3195_1_1006 P) b → False) → @LT.lt.{0} Real Real.instLT b (ec53021_3195_1_1006 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53021_3195_1_1006 P)

@[reducible] noncomputable def ec53021_3195_1_1020 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec53021_3195_1_977

theorem ec53021_3195_1_1025 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec53021_3195_1_62 (ec53021_3195_1_943 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec53021_3195_1_62 (ec53021_3195_1_943 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_62 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 260) ec53021_3195_1_62 (ec53021_3195_1_943 P)

theorem ec53021_3195_1_1027 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec53021_3195_1_62 (ec53021_3195_1_943 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec53021_3195_1_62 (ec53021_3195_1_943 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_62 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 260) ec53021_3195_1_62 (ec53021_3195_1_943 P)

theorem ec53021_3195_1_1040 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec53021_3195_1_62 (ec53021_3195_1_943 P) ec53021_3195_1_62 (ec53021_3195_1_943 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 260) ec53021_3195_1_62 (ec53021_3195_1_943 P)

@[reducible] noncomputable def ec53021_3195_1_1041 :
    Nat :=
  Nat.add ec53021_3195_1_630 ec53021_3195_1_672

theorem ec53021_3195_1_1046 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3195_1_270 ec53021_3195_1_917 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53021_3195_1_270 ec53021_3195_1_917) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_270 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec53021_3195_1_270 ec53021_3195_1_917

theorem ec53021_3195_1_1047 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3195_1_270 ec53021_3195_1_917 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3195_1_270 ec53021_3195_1_917 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec53021_3195_1_270 ec53021_3195_1_917

theorem ec53021_3195_1_1052 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3195_1_270 ec53021_3195_1_917 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53021_3195_1_270 ec53021_3195_1_917) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_270 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec53021_3195_1_270 ec53021_3195_1_917

theorem ec53021_3195_1_1053 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3195_1_270 ec53021_3195_1_917 ec53021_3195_1_270 ec53021_3195_1_917 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec53021_3195_1_270 ec53021_3195_1_917

theorem ec53021_3195_1_1059 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3195_1_1057 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3195_1_1057 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3195_1_1057 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_3195_1_1057

theorem ec53021_3195_1_1060 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_1057 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_1057 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53021_3195_1_1057

theorem ec53021_3195_1_1061 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_1057 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_1057 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_3195_1_1057

theorem ec53021_3195_1_1062 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_1057 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_1057 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3195_1_1057 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_3195_1_1057

theorem ec53021_3195_1_1063 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3195_1_1057 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3195_1_1057 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_3195_1_1057

theorem ec53021_3195_1_1064 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53021_3195_1_157 ec53021_3195_1_973 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53021_3195_1_157 ec53021_3195_1_973 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec53021_3195_1_157 ec53021_3195_1_973

theorem ec53021_3195_1_1065 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53021_3195_1_157 ec53021_3195_1_973 ec53021_3195_1_157 ec53021_3195_1_973 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec53021_3195_1_157 ec53021_3195_1_973

theorem ec53021_3195_1_1066 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53021_3195_1_125 ec53021_3195_1_971 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53021_3195_1_125 ec53021_3195_1_971) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_125 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec53021_3195_1_125 ec53021_3195_1_971

theorem ec53021_3195_1_1070 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53021_3195_1_157 ec53021_3195_1_973 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53021_3195_1_157 ec53021_3195_1_973) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_157 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec53021_3195_1_157 ec53021_3195_1_973

theorem ec53021_3195_1_1071 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53021_3195_1_125 ec53021_3195_1_971 ec53021_3195_1_125 ec53021_3195_1_971 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec53021_3195_1_125 ec53021_3195_1_971

theorem ec53021_3195_1_1072 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53021_3195_1_125 ec53021_3195_1_971 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53021_3195_1_125 ec53021_3195_1_971) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_125 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec53021_3195_1_125 ec53021_3195_1_971

theorem ec53021_3195_1_1073 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53021_3195_1_125 ec53021_3195_1_971 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53021_3195_1_125 ec53021_3195_1_971 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec53021_3195_1_125 ec53021_3195_1_971

theorem ec53021_3195_1_1076 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53021_3195_1_157 ec53021_3195_1_973 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53021_3195_1_157 ec53021_3195_1_973) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_157 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec53021_3195_1_157 ec53021_3195_1_973

theorem ec53021_3195_1_1077 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3195_1_1075 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3195_1_1075 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_3195_1_1075

theorem ec53021_3195_1_1079 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_1075 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_1075 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53021_3195_1_1075

theorem ec53021_3195_1_1080 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_1068 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_1068 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_3195_1_1068

theorem ec53021_3195_1_1081 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_1075 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_1075 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_3195_1_1075

theorem ec53021_3195_1_1084 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_1068 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_1068 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53021_3195_1_1068

theorem ec53021_3195_1_1087 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3021024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3021024) ec53021_3195_1_151 (ec53021_3195_1_992 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3021024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3021024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3021024) ec53021_3195_1_151 (ec53021_3195_1_992 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_151 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3021024) ec53021_3195_1_151 (ec53021_3195_1_992 P)

theorem ec53021_3195_1_1088 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3021024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3021024) ec53021_3195_1_151 (ec53021_3195_1_992 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3021024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3021024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3021024) ec53021_3195_1_151 (ec53021_3195_1_992 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3021024) ec53021_3195_1_151 (ec53021_3195_1_992 P)

theorem ec53021_3195_1_1092 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3021024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3021024) ec53021_3195_1_151 (ec53021_3195_1_992 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3021024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3021024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3021024) ec53021_3195_1_151 (ec53021_3195_1_992 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_151 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3021024) ec53021_3195_1_151 (ec53021_3195_1_992 P)

theorem ec53021_3195_1_1093 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 167124) ec53021_3195_1_129 (ec53021_3195_1_995 P) ec53021_3195_1_129 (ec53021_3195_1_995 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 167124) ec53021_3195_1_129 (ec53021_3195_1_995 P)

theorem ec53021_3195_1_1094 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3021024) ec53021_3195_1_151 (ec53021_3195_1_992 P) ec53021_3195_1_151 (ec53021_3195_1_992 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3021024) ec53021_3195_1_151 (ec53021_3195_1_992 P)

theorem ec53021_3195_1_1095 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 167124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 167124) ec53021_3195_1_129 (ec53021_3195_1_995 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 167124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 167124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 167124) ec53021_3195_1_129 (ec53021_3195_1_995 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_129 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 167124) ec53021_3195_1_129 (ec53021_3195_1_995 P)

theorem ec53021_3195_1_1102 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 167124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 167124) ec53021_3195_1_129 (ec53021_3195_1_995 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 167124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 167124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 167124) ec53021_3195_1_129 (ec53021_3195_1_995 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_129 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 167124) ec53021_3195_1_129 (ec53021_3195_1_995 P)

theorem ec53021_3195_1_1104 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 167124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 167124) ec53021_3195_1_129 (ec53021_3195_1_995 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 167124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 167124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 167124) ec53021_3195_1_129 (ec53021_3195_1_995 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 167124) ec53021_3195_1_129 (ec53021_3195_1_995 P)

theorem ec53021_3195_1_1105 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1091 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1091 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_1091 P)

theorem ec53021_3195_1_1106 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1097 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1097 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3195_1_1097 P)

theorem ec53021_3195_1_1109 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53021_3195_1_100 (ec53021_3195_1_1029 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53021_3195_1_100 (ec53021_3195_1_1029 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_100 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec53021_3195_1_100 (ec53021_3195_1_1029 P)

theorem ec53021_3195_1_1110 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1097 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1097 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3195_1_1097 P)

theorem ec53021_3195_1_1111 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1091 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1091 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3195_1_1091 P)

theorem ec53021_3195_1_1112 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53021_3195_1_100 (ec53021_3195_1_1029 P) ec53021_3195_1_100 (ec53021_3195_1_1029 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec53021_3195_1_100 (ec53021_3195_1_1029 P)

theorem ec53021_3195_1_1113 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53021_3195_1_100 (ec53021_3195_1_1029 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53021_3195_1_100 (ec53021_3195_1_1029 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_100 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec53021_3195_1_100 (ec53021_3195_1_1029 P)

theorem ec53021_3195_1_1114 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1091 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1091 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3195_1_1091 P)

theorem ec53021_3195_1_1115 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1097 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1097 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_1097 P)

theorem ec53021_3195_1_1116 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1107 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_3195_1_1107 P)

theorem ec53021_3195_1_1121 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 ec53021_3195_1_1045 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3195_1_161 ec53021_3195_1_1045) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_161 d) :=
  ec53021_3195_1_251 ec53021_3195_1_1045

theorem ec53021_3195_1_1122 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 ec53021_3195_1_1045 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3195_1_161 ec53021_3195_1_1045) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_161 d) :=
  ec53021_3195_1_256 ec53021_3195_1_1045

theorem ec53021_3195_1_1128 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 ec53021_3195_1_1045 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 ec53021_3195_1_1045 d t :=
  ec53021_3195_1_265 ec53021_3195_1_1045

theorem ec53021_3195_1_1130 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 ec53021_3195_1_1045 ec53021_3195_1_161 ec53021_3195_1_1045 :=
  ec53021_3195_1_234 ec53021_3195_1_1045

theorem ec53021_3195_1_1133 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_1125 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_1125 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_3195_1_1125

theorem ec53021_3195_1_1135 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_1125 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_1125 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53021_3195_1_1125

theorem ec53021_3195_1_1144 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 (ec53021_3195_1_1069 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3195_1_161 (ec53021_3195_1_1069 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_161 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_251 (ec53021_3195_1_1069 P)

theorem ec53021_3195_1_1145 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 (ec53021_3195_1_1069 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 (ec53021_3195_1_1069 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_265 (ec53021_3195_1_1069 P)

theorem ec53021_3195_1_1149 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 (ec53021_3195_1_1069 P) ec53021_3195_1_161 (ec53021_3195_1_1069 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_234 (ec53021_3195_1_1069 P)

theorem ec53021_3195_1_1153 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 (ec53021_3195_1_1069 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3195_1_161 (ec53021_3195_1_1069 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_161 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_256 (ec53021_3195_1_1069 P)

theorem ec53021_3195_1_1155 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1152 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1152 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_1152 P)

theorem ec53021_3195_1_1157 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1152 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1152 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3195_1_1152 P)

theorem ec53021_3195_1_1183 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec53021_3195_1_962 P r) (ec53021_3195_1_595 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_962 P r) (ec53021_3195_1_595 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53021_3195_1_962 P r) (ec53021_3195_1_595 P)

theorem ec53021_3195_1_1184 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_1057 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3195_1_113) ec53021_3195_1_359 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3195_1_1057 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53021_3195_1_113)) (Nat.mul n ec53021_3195_1_359) :=
  ec53021_3195_1_1061 ec53021_3195_1_113 ec53021_3195_1_359

theorem ec53021_3195_1_1192 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 756134916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756134916) ec53021_3195_1_89 (ec53021_3195_1_1147 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756134916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 756134916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 756134916) ec53021_3195_1_89 (ec53021_3195_1_1147 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_89 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 756134916) ec53021_3195_1_89 (ec53021_3195_1_1147 P)

theorem ec53021_3195_1_1195 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756134916) ec53021_3195_1_89 (ec53021_3195_1_1147 P) ec53021_3195_1_89 (ec53021_3195_1_1147 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 756134916) ec53021_3195_1_89 (ec53021_3195_1_1147 P)

theorem ec53021_3195_1_1198 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 756134916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756134916) ec53021_3195_1_89 (ec53021_3195_1_1147 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 756134916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 756134916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 756134916) ec53021_3195_1_89 (ec53021_3195_1_1147 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_89 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 756134916) ec53021_3195_1_89 (ec53021_3195_1_1147 P)

theorem ec53021_3195_1_1200 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10214441984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10214441984) ec53021_3195_1_168 (ec53021_3195_1_1137 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10214441984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10214441984) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10214441984) ec53021_3195_1_168 (ec53021_3195_1_1137 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_168 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10214441984) ec53021_3195_1_168 (ec53021_3195_1_1137 P)

theorem ec53021_3195_1_1201 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10214441984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10214441984) ec53021_3195_1_168 (ec53021_3195_1_1137 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10214441984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10214441984) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10214441984) ec53021_3195_1_168 (ec53021_3195_1_1137 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_168 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10214441984) ec53021_3195_1_168 (ec53021_3195_1_1137 P)

theorem ec53021_3195_1_1203 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1189 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1189 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1189 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_1189 P)

theorem ec53021_3195_1_1205 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10214441984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10214441984) ec53021_3195_1_168 (ec53021_3195_1_1137 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10214441984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10214441984) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10214441984) ec53021_3195_1_168 (ec53021_3195_1_1137 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10214441984) ec53021_3195_1_168 (ec53021_3195_1_1137 P)

theorem ec53021_3195_1_1206 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10214441984) ec53021_3195_1_168 (ec53021_3195_1_1137 P) ec53021_3195_1_168 (ec53021_3195_1_1137 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10214441984) ec53021_3195_1_168 (ec53021_3195_1_1137 P)

theorem ec53021_3195_1_1210 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1204 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1204 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3195_1_1204 P)

theorem ec53021_3195_1_1211 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35443720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35443720) ec53021_3195_1_146 (ec53021_3195_1_1151 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35443720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35443720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35443720) ec53021_3195_1_146 (ec53021_3195_1_1151 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_146 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 35443720) ec53021_3195_1_146 (ec53021_3195_1_1151 P)

theorem ec53021_3195_1_1212 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35443720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35443720) ec53021_3195_1_146 (ec53021_3195_1_1151 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35443720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35443720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35443720) ec53021_3195_1_146 (ec53021_3195_1_1151 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 35443720) ec53021_3195_1_146 (ec53021_3195_1_1151 P)

theorem ec53021_3195_1_1216 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1204 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1204 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3195_1_1204 P)

theorem ec53021_3195_1_1217 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35443720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35443720) ec53021_3195_1_146 (ec53021_3195_1_1151 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35443720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35443720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35443720) ec53021_3195_1_146 (ec53021_3195_1_1151 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_146 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 35443720) ec53021_3195_1_146 (ec53021_3195_1_1151 P)

theorem ec53021_3195_1_1218 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1204 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1204 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1204 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_1204 P)

theorem ec53021_3195_1_1219 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1204 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1204 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_1204 P)

theorem ec53021_3195_1_1221 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35443720) ec53021_3195_1_146 (ec53021_3195_1_1151 P) ec53021_3195_1_146 (ec53021_3195_1_1151 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 35443720) ec53021_3195_1_146 (ec53021_3195_1_1151 P)

@[reducible] noncomputable def ec53021_3195_1_1276 :
    Nat :=
  Nat.add ec53021_3195_1_779 ec53021_3195_1_1020

theorem ec53021_3195_1_1349 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53021_3195_1_159 ec53021_3195_1_721 ec53021_3195_1_85 ec53021_3195_1_540 :=
  ec53021_3195_1_866 ec53021_3195_1_85 ec53021_3195_1_56 ec53021_3195_1_540 ec53021_3195_1_862

theorem ec53021_3195_1_1367 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53021_3195_1_94 ec53021_3195_1_833 ec53021_3195_1_47 ec53021_3195_1_344 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec53021_3195_1_94 ec53021_3195_1_833 ec53021_3195_1_47 ec53021_3195_1_549 ec53021_3195_1_344 ec53021_3195_1_911

theorem ec53021_3195_1_1404 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_3195_1_77 ec53021_3195_1_871 ec53021_3195_1_26 ec53021_3195_1_316 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec53021_3195_1_77 ec53021_3195_1_871 ec53021_3195_1_26 ec53021_3195_1_631 ec53021_3195_1_316 ec53021_3195_1_969

theorem ec53021_3195_1_1442 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3195_1_270 ec53021_3195_1_917 ec53021_3195_1_152 ec53021_3195_1_731 :=
  ec53021_3195_1_1047 ec53021_3195_1_152 ec53021_3195_1_55 ec53021_3195_1_731 ec53021_3195_1_1053

theorem ec53021_3195_1_1446 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53021_3195_1_157 ec53021_3195_1_973 ec53021_3195_1_58 ec53021_3195_1_827 :=
  ec53021_3195_1_1064 ec53021_3195_1_58 ec53021_3195_1_56 ec53021_3195_1_827 ec53021_3195_1_1065

theorem ec53021_3195_1_1447 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53021_3195_1_125 ec53021_3195_1_971 ec53021_3195_1_82 ec53021_3195_1_832 :=
  ec53021_3195_1_1073 ec53021_3195_1_82 ec53021_3195_1_55 ec53021_3195_1_832 ec53021_3195_1_1071

theorem ec53021_3195_1_1455 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53021_3195_1_159 ec53021_3195_1_721 ec53021_3195_1_40 ec53021_3195_1_300 :=
  ec53021_3195_1_866 ec53021_3195_1_40 ec53021_3195_1_53 ec53021_3195_1_300 ec53021_3195_1_1349

theorem ec53021_3195_1_1482 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 ec53021_3195_1_1045 ec53021_3195_1_79 ec53021_3195_1_539 :=
  ec53021_3195_1_1128 ec53021_3195_1_79 ec53021_3195_1_657 ec53021_3195_1_539 ec53021_3195_1_1130

theorem ec53021_3195_1_1521 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3195_1_270 ec53021_3195_1_917 ec53021_3195_1_63 ec53021_3195_1_538 :=
  ec53021_3195_1_1047 ec53021_3195_1_63 ec53021_3195_1_53 ec53021_3195_1_538 ec53021_3195_1_1442

theorem ec53021_3195_1_1531 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53021_3195_1_125 ec53021_3195_1_971 ec53021_3195_1_36 ec53021_3195_1_313 :=
  ec53021_3195_1_1073 ec53021_3195_1_36 ec53021_3195_1_549 ec53021_3195_1_313 ec53021_3195_1_1447

theorem ec53021_3195_1_1532 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53021_3195_1_157 ec53021_3195_1_973 ec53021_3195_1_18 ec53021_3195_1_318 :=
  ec53021_3195_1_1064 ec53021_3195_1_18 ec53021_3195_1_549 ec53021_3195_1_318 ec53021_3195_1_1446

theorem ec53021_3195_1_1534 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 ec53021_3195_1_1045 ec53021_3195_1_43 ec53021_3195_1_333 :=
  ec53021_3195_1_1128 ec53021_3195_1_43 ec53021_3195_1_54 ec53021_3195_1_333 ec53021_3195_1_1482

theorem ec53021_3195_1_1559 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3195_1_270 ec53021_3195_1_917 ec53021_3195_1_21 ec53021_3195_1_334 :=
  ec53021_3195_1_1047 ec53021_3195_1_21 ec53021_3195_1_54 ec53021_3195_1_334 ec53021_3195_1_1521

end Plan

/-! ## Assembling on common lists -/

/-! ## Invoking the construction at sufficiently large q -/

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


