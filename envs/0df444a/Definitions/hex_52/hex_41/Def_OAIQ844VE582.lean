-- Prove2me | Definitions.hex_52.hex_41.Def_OAIQ844VE582
-- name    : OAIQ844VE582
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T07:16:38.61213+00:00
-- url     : https://prove2.me/theorems/524104f1-00f2-5e9b-87fd-150b790595cb
-- title:
--   Definitions bundle OAIQ844VE582 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 730 declarations of OpenAI's Lean: 357 definitions and 373 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_164`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_166`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_167`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_170`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_176`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_179`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_180`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_185`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_186`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_187`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_189`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_192`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_197`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_199`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_200`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_201`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_203`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_204`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_207`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_208`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_212`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_214`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_215`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_216`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_218`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_219`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_220`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_221`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec53021_1634_1_224` and 317 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_NetworkExistence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/NetworkExistence.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE554` and `OAIQ844VE568` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE590`.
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
import Definitions.hex_b4.hex_aa.Def_OAIQ844VE554
import Definitions.hex_94.hex_76.Def_OAIQ844VE568

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_NetworkExistence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec53021_1634_1_4 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.hS (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

theorem ec53021_1634_1_6 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

theorem ec53021_1634_1_8 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1

theorem ec53021_1634_1_17 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_1634_1_6 P).2

theorem ec53021_1634_1_27 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Even.{0} Nat instAddNat n → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_1634_1_0 P) n)) (@LT.lt.{0} Real Real.instLT (ec53021_1634_1_0 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_1634_1_0 P) n)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec53021_1634_1_0 P)

@[reducible] noncomputable def ec53021_1634_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_16 (nat_lit 1)

theorem ec53021_1634_1_35 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_1634_1_0 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_1634_1_0 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_1634_1_0 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_1634_1_0 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_1634_1_0 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_1634_1_0 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_1634_1_0 P) → @LE.le.{0} Real Real.instLE (ec53021_1634_1_0 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_1634_1_0 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec53021_1634_1_0 P)

theorem ec53021_1634_1_41 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_1634_1_0 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_1634_1_0 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_1634_1_0 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_1634_1_0 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_1634_1_0 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_1634_1_0 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_1634_1_0 P) → @LE.le.{0} Real Real.instLE (ec53021_1634_1_0 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_1634_1_0 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53021_1634_1_0 P)

@[reducible] noncomputable def ec53021_1634_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_1634_1_16 (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_49 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_39

@[reducible] noncomputable def ec53021_1634_1_50 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_1634_1_32

@[reducible] noncomputable def ec53021_1634_1_53 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_32

@[reducible] noncomputable def ec53021_1634_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_1634_1_39

@[reducible] noncomputable def ec53021_1634_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_1634_1_44

@[reducible] noncomputable def ec53021_1634_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_44

theorem ec53021_1634_1_63 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec53021_1634_1_44) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_1634_1_44 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_1634_1_44 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec53021_1634_1_44

@[reducible] noncomputable def ec53021_1634_1_64 :
    Nat :=
  ec53021_1634_1_50 (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_66 :
    Nat :=
  ec53021_1634_1_55 (nat_lit 1)

theorem ec53021_1634_1_67 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec53021_1634_1_44) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_1634_1_44 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec53021_1634_1_44 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_1634_1_44 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec53021_1634_1_44

theorem ec53021_1634_1_68 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec53021_1634_1_44), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_1634_1_44 s ec53021_1634_1_44 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec53021_1634_1_44

@[reducible] noncomputable def ec53021_1634_1_69 :
    Nat :=
  ec53021_1634_1_49 (nat_lit 1)

theorem ec53021_1634_1_71 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec53021_1634_1_44) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_1634_1_44 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec53021_1634_1_44 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_44 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec53021_1634_1_44

@[reducible] noncomputable def ec53021_1634_1_72 :
    Nat :=
  ec53021_1634_1_56 (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_73 :
    Nat :=
  ec53021_1634_1_53 (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_74 :
    Nat :=
  ec53021_1634_1_58 (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_80 :
    Nat → Nat :=
  Nat.add ec53021_1634_1_66

@[reducible] noncomputable def ec53021_1634_1_81 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec53021_1634_1_64

@[reducible] noncomputable def ec53021_1634_1_82 :
    Nat :=
  ec53021_1634_1_55 ec53021_1634_1_14

@[reducible] noncomputable def ec53021_1634_1_83 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_1634_1_73

@[reducible] noncomputable def ec53021_1634_1_86 :
    Nat :=
  ec53021_1634_1_58 ec53021_1634_1_2

@[reducible] noncomputable def ec53021_1634_1_87 :
    Nat :=
  ec53021_1634_1_56 ec53021_1634_1_2

@[reducible] noncomputable def ec53021_1634_1_88 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_1634_1_74

@[reducible] noncomputable def ec53021_1634_1_89 :
    Nat :=
  ec53021_1634_1_80 (nat_lit 0)

@[reducible] noncomputable def ec53021_1634_1_90 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_1634_1_69

@[reducible] noncomputable def ec53021_1634_1_92 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec53021_1634_1_72

@[reducible] noncomputable def ec53021_1634_1_93 :
    Nat :=
  ec53021_1634_1_49 ec53021_1634_1_14

@[reducible] noncomputable def ec53021_1634_1_94 :
    Nat :=
  ec53021_1634_1_53 ec53021_1634_1_3

@[reducible] noncomputable def ec53021_1634_1_98 :
    Nat :=
  Nat.add ec53021_1634_1_87 (nat_lit 0)

@[reducible] noncomputable def ec53021_1634_1_100 :
    Nat :=
  Nat.mul (nat_lit 1000) ec53021_1634_1_82

@[reducible] noncomputable def ec53021_1634_1_102 :
    Nat :=
  Nat.mul (nat_lit 1000) ec53021_1634_1_93

@[reducible] noncomputable def ec53021_1634_1_103 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec53021_1634_1_83

@[reducible] noncomputable def ec53021_1634_1_105 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec53021_1634_1_88

@[reducible] noncomputable def ec53021_1634_1_108 :
    Nat → Nat :=
  Nat.add ec53021_1634_1_105

theorem ec53021_1634_1_109 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_1634_1_0 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_1634_1_0 P) ec53021_1634_1_36)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_1634_1_0 P) ec53021_1634_1_36)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_1634_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_1634_1_0 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_1634_1_0 P) → @LE.le.{0} Real Real.instLE (ec53021_1634_1_0 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_1634_1_0 P) ec53021_1634_1_36) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_1634_1_35 P ec53021_1634_1_36 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec53021_1634_1_110 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_1634_1_0 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_1634_1_0 P) ec53021_1634_1_36)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_1634_1_0 P) ec53021_1634_1_36)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_1634_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_1634_1_0 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_1634_1_0 P) → @LE.le.{0} Real Real.instLE (ec53021_1634_1_0 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_1634_1_0 P) ec53021_1634_1_36) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_1634_1_41 P ec53021_1634_1_36 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec53021_1634_1_111 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_1634_1_0 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_1634_1_0 P) ec53021_1634_1_34)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_1634_1_0 P) ec53021_1634_1_34)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_1634_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_1634_1_0 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_1634_1_0 P) → @LE.le.{0} Real Real.instLE (ec53021_1634_1_0 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_1634_1_0 P) ec53021_1634_1_34) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_1634_1_35 P ec53021_1634_1_34 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec53021_1634_1_117 :
    Nat :=
  Nat.add ec53021_1634_1_100 ec53021_1634_1_69

@[reducible] noncomputable def ec53021_1634_1_118 :
    Nat :=
  Nat.add ec53021_1634_1_81 ec53021_1634_1_94

@[reducible] noncomputable def ec53021_1634_1_121 :
    Nat :=
  Nat.add ec53021_1634_1_92 ec53021_1634_1_86

@[reducible] noncomputable def ec53021_1634_1_128 :
    Nat :=
  ec53021_1634_1_80 ec53021_1634_1_102

@[reducible] noncomputable def ec53021_1634_1_148 :
    Nat :=
  ec53021_1634_1_108 ec53021_1634_1_98

theorem ec53021_1634_1_153 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_1634_1_44 (ec53021_1634_1_125 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec53021_1634_1_44 (ec53021_1634_1_125 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_1634_1_44 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_67 (ec53021_1634_1_125 P)

theorem ec53021_1634_1_154 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_1634_1_44 (ec53021_1634_1_125 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec53021_1634_1_44 (ec53021_1634_1_125 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_44 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_71 (ec53021_1634_1_125 P)

theorem ec53021_1634_1_157 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_1634_1_44 (ec53021_1634_1_125 P) ec53021_1634_1_44 (ec53021_1634_1_125 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_68 (ec53021_1634_1_125 P)

theorem ec53021_1634_1_159 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_156 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_156 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_156 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_1634_1_156 P)

theorem ec53021_1634_1_162 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_156 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_156 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_156 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_1634_1_156 P)

theorem ec53021_1634_1_163 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec53021_1634_1_140) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53021_1634_1_140 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

@[reducible] noncomputable def ec53021_1634_1_164 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_1634_1_158

@[reducible] noncomputable def ec53021_1634_1_166 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_158

@[reducible] noncomputable def ec53021_1634_1_167 :
    Nat :=
  ec53021_1634_1_166 (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_170 :
    Nat :=
  ec53021_1634_1_164 (nat_lit 1)

theorem ec53021_1634_1_171 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec53021_1634_1_165 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53021_1634_1_165 P))) (ec53021_1634_1_165 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53021_1634_1_165 P)

theorem ec53021_1634_1_173 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec53021_1634_1_165 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_1634_1_171 P).1

theorem ec53021_1634_1_174 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec53021_1634_1_16 (ec53021_1634_1_150 P) ec53021_1634_1_16 (ec53021_1634_1_150 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4) ec53021_1634_1_16 (ec53021_1634_1_150 P)

@[reducible] noncomputable def ec53021_1634_1_176 :
    Nat :=
  ec53021_1634_1_164 ec53021_1634_1_1

@[reducible] noncomputable def ec53021_1634_1_179 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_1634_1_167

@[reducible] noncomputable def ec53021_1634_1_180 :
    Nat :=
  ec53021_1634_1_166 ec53021_1634_1_1

theorem ec53021_1634_1_183 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec53021_1634_1_182 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53021_1634_1_182 P))) (ec53021_1634_1_182 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53021_1634_1_182 P)

@[reducible] noncomputable def ec53021_1634_1_185 :
    Nat :=
  ec53021_1634_1_164 ec53021_1634_1_37

@[reducible] noncomputable def ec53021_1634_1_186 :
    Nat :=
  ec53021_1634_1_166 ec53021_1634_1_37

@[reducible] noncomputable def ec53021_1634_1_187 :
    Nat :=
  Nat.mul (nat_lit 594) ec53021_1634_1_176

@[reducible] noncomputable def ec53021_1634_1_189 :
    Nat :=
  ec53021_1634_1_15 ec53021_1634_1_179

@[reducible] noncomputable def ec53021_1634_1_192 :
    Nat :=
  ec53021_1634_1_164 ec53021_1634_1_61

@[reducible] noncomputable def ec53021_1634_1_193 :
    Nat :=
  ec53021_1634_1_166 ec53021_1634_1_61

theorem ec53021_1634_1_195 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_1634_1_184 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_1634_1_184 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_1634_1_184 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_1634_1_184 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_1634_1_184 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_1634_1_184 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_1634_1_184 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_1634_1_184 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_1634_1_184 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_1634_1_184 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_1634_1_184 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_1634_1_184 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_1634_1_184 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_1634_1_184 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_1634_1_184 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_1634_1_184 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_1634_1_184 P) → @LE.le.{0} Real Real.instLE (ec53021_1634_1_184 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_1634_1_184 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_1634_1_184 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_1634_1_184 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_1634_1_184 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_1634_1_184 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_1634_1_184 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_1634_1_184 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_1634_1_184 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53021_1634_1_184 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec53021_1634_1_197 :
    Nat :=
  Nat.mul (nat_lit 196) ec53021_1634_1_193

@[reducible] noncomputable def ec53021_1634_1_199 :
    Nat :=
  ec53021_1634_1_164 ec53021_1634_1_91

@[reducible] noncomputable def ec53021_1634_1_200 :
    Nat :=
  ec53021_1634_1_166 ec53021_1634_1_91

@[reducible] noncomputable def ec53021_1634_1_201 :
    Nat :=
  Nat.mul (nat_lit 214) ec53021_1634_1_192

@[reducible] noncomputable def ec53021_1634_1_203 :
    Nat :=
  ec53021_1634_1_166 ec53021_1634_1_95

@[reducible] noncomputable def ec53021_1634_1_204 :
    Nat :=
  ec53021_1634_1_164 ec53021_1634_1_95

@[reducible] noncomputable def ec53021_1634_1_207 :
    Nat :=
  ec53021_1634_1_166 ec53021_1634_1_106

@[reducible] noncomputable def ec53021_1634_1_208 :
    Nat :=
  ec53021_1634_1_164 ec53021_1634_1_106

@[reducible] noncomputable def ec53021_1634_1_212 :
    Nat :=
  ec53021_1634_1_166 ec53021_1634_1_112

@[reducible] noncomputable def ec53021_1634_1_214 :
    Nat :=
  ec53021_1634_1_164 ec53021_1634_1_112

@[reducible] noncomputable def ec53021_1634_1_215 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_211

@[reducible] noncomputable def ec53021_1634_1_216 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_1634_1_211

theorem ec53021_1634_1_217 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec53021_1634_1_122 (ec53021_1634_1_132 P)) (ec53021_1634_1_132 P) Bool.false (nat_lit 1000) (nat_lit 1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_1634_1_122 (ec53021_1634_1_132 P) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))

@[reducible] noncomputable def ec53021_1634_1_218 :
    Nat :=
  ec53021_1634_1_166 ec53021_1634_1_116

@[reducible] noncomputable def ec53021_1634_1_219 :
    Nat :=
  ec53021_1634_1_164 ec53021_1634_1_116

@[reducible] noncomputable def ec53021_1634_1_220 :
    Nat :=
  ec53021_1634_1_216 (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_221 :
    Nat :=
  ec53021_1634_1_215 (nat_lit 1)

@[reducible] noncomputable def ec53021_1634_1_224 :
    Nat :=
  ec53021_1634_1_216 ec53021_1634_1_7

@[reducible] noncomputable def ec53021_1634_1_225 :
    Nat :=
  ec53021_1634_1_164 ec53021_1634_1_127

@[reducible] noncomputable def ec53021_1634_1_227 :
    Nat :=
  ec53021_1634_1_166 ec53021_1634_1_127

@[reducible] noncomputable def ec53021_1634_1_228 :
    Nat :=
  ec53021_1634_1_215 ec53021_1634_1_7

theorem ec53021_1634_1_230 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_1634_1_32 ec53021_1634_1_206 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53021_1634_1_32 ec53021_1634_1_206) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_32 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec53021_1634_1_32 ec53021_1634_1_206

theorem ec53021_1634_1_232 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_1634_1_32 ec53021_1634_1_206 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53021_1634_1_32 ec53021_1634_1_206) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_1634_1_32 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec53021_1634_1_32 ec53021_1634_1_206

theorem ec53021_1634_1_234 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_1634_1_32 ec53021_1634_1_206 ec53021_1634_1_32 ec53021_1634_1_206 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec53021_1634_1_32 ec53021_1634_1_206

@[reducible] noncomputable def ec53021_1634_1_235 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53021_1634_1_228

@[reducible] noncomputable def ec53021_1634_1_236 :
    Nat :=
  Nat.mul (nat_lit 69) ec53021_1634_1_224

@[reducible] noncomputable def ec53021_1634_1_237 :
    Nat :=
  ec53021_1634_1_215 ec53021_1634_1_47

@[reducible] noncomputable def ec53021_1634_1_238 :
    Nat :=
  ec53021_1634_1_216 ec53021_1634_1_47

@[reducible] noncomputable def ec53021_1634_1_239 :
    Nat :=
  ec53021_1634_1_164 ec53021_1634_1_135

@[reducible] noncomputable def ec53021_1634_1_240 :
    Nat :=
  Nat.mul (nat_lit 10) ec53021_1634_1_225

@[reducible] noncomputable def ec53021_1634_1_241 :
    Nat :=
  ec53021_1634_1_166 ec53021_1634_1_135

@[reducible] noncomputable def ec53021_1634_1_242 :
    Nat :=
  Nat.mul (nat_lit 3) ec53021_1634_1_227

@[reducible] noncomputable def ec53021_1634_1_243 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_1634_1_228

@[reducible] noncomputable def ec53021_1634_1_244 :
    Nat :=
  ec53021_1634_1_166 ec53021_1634_1_146

@[reducible] noncomputable def ec53021_1634_1_245 :
    Nat :=
  ec53021_1634_1_164 ec53021_1634_1_146

@[reducible] noncomputable def ec53021_1634_1_246 :
    Nat :=
  ec53021_1634_1_216 ec53021_1634_1_65

@[reducible] noncomputable def ec53021_1634_1_247 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_1634_1_238

@[reducible] noncomputable def ec53021_1634_1_249 :
    Nat :=
  ec53021_1634_1_215 ec53021_1634_1_65

@[reducible] noncomputable def ec53021_1634_1_250 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8356297759544466)) ec53021_1634_1_243

@[reducible] noncomputable def ec53021_1634_1_252 :
    Nat :=
  ec53021_1634_1_215 ec53021_1634_1_85

@[reducible] noncomputable def ec53021_1634_1_253 :
    Nat :=
  ec53021_1634_1_216 ec53021_1634_1_85

@[reducible] noncomputable def ec53021_1634_1_254 :
    Nat :=
  ec53021_1634_1_166 ec53021_1634_1_152

@[reducible] noncomputable def ec53021_1634_1_255 :
    Nat :=
  ec53021_1634_1_164 ec53021_1634_1_152

@[reducible] noncomputable def ec53021_1634_1_256 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_1634_1_249

@[reducible] noncomputable def ec53021_1634_1_257 :
    Nat :=
  Nat.mul (nat_lit 594) ec53021_1634_1_246

@[reducible] noncomputable def ec53021_1634_1_258 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_1634_1_254

@[reducible] noncomputable def ec53021_1634_1_259 :
    Nat :=
  ec53021_1634_1_215 ec53021_1634_1_99

@[reducible] noncomputable def ec53021_1634_1_260 :
    Nat :=
  Nat.mul (nat_lit 3) ec53021_1634_1_254

@[reducible] noncomputable def ec53021_1634_1_261 :
    Nat :=
  Nat.mul (nat_lit 10) ec53021_1634_1_255

@[reducible] noncomputable def ec53021_1634_1_262 :
    Nat :=
  ec53021_1634_1_216 ec53021_1634_1_99

@[reducible] noncomputable def ec53021_1634_1_263 :
    Nat :=
  ec53021_1634_1_215 ec53021_1634_1_107

@[reducible] noncomputable def ec53021_1634_1_264 :
    Nat :=
  ec53021_1634_1_216 ec53021_1634_1_107

@[reducible] noncomputable def ec53021_1634_1_265 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_1634_1_262

@[reducible] noncomputable def ec53021_1634_1_266 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_1634_1_259

@[reducible] noncomputable def ec53021_1634_1_267 :
    Nat :=
  ec53021_1634_1_216 ec53021_1634_1_113

theorem ec53021_1634_1_268 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_1634_1_44 ec53021_1634_1_251 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec53021_1634_1_44 ec53021_1634_1_251) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_1634_1_44 d) :=
  ec53021_1634_1_67 ec53021_1634_1_251

theorem ec53021_1634_1_270 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_1634_1_44 ec53021_1634_1_251 ec53021_1634_1_44 ec53021_1634_1_251 :=
  ec53021_1634_1_68 ec53021_1634_1_251

@[reducible] noncomputable def ec53021_1634_1_271 :
    Nat :=
  ec53021_1634_1_215 ec53021_1634_1_113

theorem ec53021_1634_1_272 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_1634_1_44 ec53021_1634_1_251 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec53021_1634_1_44 ec53021_1634_1_251) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_44 d) :=
  ec53021_1634_1_71 ec53021_1634_1_251

@[reducible] noncomputable def ec53021_1634_1_273 :
    Nat :=
  ec53021_1634_1_216 ec53021_1634_1_115

@[reducible] noncomputable def ec53021_1634_1_274 :
    Nat :=
  ec53021_1634_1_215 ec53021_1634_1_115

@[reducible] noncomputable def ec53021_1634_1_275 :
    Nat :=
  Nat.add ec53021_1634_1_170 ec53021_1634_1_180

@[reducible] noncomputable def ec53021_1634_1_276 :
    Nat :=
  Nat.mul (nat_lit 300) ec53021_1634_1_271

@[reducible] noncomputable def ec53021_1634_1_277 :
    Nat :=
  Nat.mul (nat_lit 10000) ec53021_1634_1_267

@[reducible] noncomputable def ec53021_1634_1_279 :
    Nat :=
  ec53021_1634_1_215 ec53021_1634_1_124

@[reducible] noncomputable def ec53021_1634_1_280 :
    Nat :=
  ec53021_1634_1_216 ec53021_1634_1_124

@[reducible] noncomputable def ec53021_1634_1_281 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53021_1634_1_273

@[reducible] noncomputable def ec53021_1634_1_282 :
    Nat :=
  ec53021_1634_1_15 ec53021_1634_1_275

@[reducible] noncomputable def ec53021_1634_1_283 :
    Nat :=
  ec53021_1634_1_216 ec53021_1634_1_133

@[reducible] noncomputable def ec53021_1634_1_284 :
    Nat :=
  Nat.mul (nat_lit 300) ec53021_1634_1_280

@[reducible] noncomputable def ec53021_1634_1_285 :
    Nat :=
  Nat.mul (nat_lit 214) ec53021_1634_1_279

@[reducible] noncomputable def ec53021_1634_1_286 :
    Nat :=
  ec53021_1634_1_215 ec53021_1634_1_133

@[reducible] noncomputable def ec53021_1634_1_288 :
    Nat :=
  ec53021_1634_1_215 ec53021_1634_1_145

@[reducible] noncomputable def ec53021_1634_1_289 :
    Nat :=
  ec53021_1634_1_216 ec53021_1634_1_145

@[reducible] noncomputable def ec53021_1634_1_290 :
    Nat :=
  ec53021_1634_1_215 ec53021_1634_1_149

@[reducible] noncomputable def ec53021_1634_1_291 :
    Nat :=
  ec53021_1634_1_216 ec53021_1634_1_149

theorem ec53021_1634_1_292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_1634_1_44 (ec53021_1634_1_125 P) ec53021_1634_1_2 ec53021_1634_1_101 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_63 (ec53021_1634_1_125 P) ec53021_1634_1_2 (ec53021_1634_1_0 P) ec53021_1634_1_101 (ec53021_1634_1_157 P)

@[reducible] noncomputable def ec53021_1634_1_293 :
    Nat :=
  ec53021_1634_1_215 ec53021_1634_1_161

@[reducible] noncomputable def ec53021_1634_1_294 :
    Nat :=
  Nat.add ec53021_1634_1_201 ec53021_1634_1_186

@[reducible] noncomputable def ec53021_1634_1_295 :
    Nat :=
  ec53021_1634_1_216 ec53021_1634_1_161

@[reducible] noncomputable def ec53021_1634_1_296 :
    Nat :=
  ec53021_1634_1_215 ec53021_1634_1_169

@[reducible] noncomputable def ec53021_1634_1_297 :
    Nat :=
  ec53021_1634_1_216 ec53021_1634_1_169

@[reducible] noncomputable def ec53021_1634_1_298 :
    Nat :=
  ec53021_1634_1_12 ec53021_1634_1_294

@[reducible] noncomputable def ec53021_1634_1_300 :
    Nat :=
  ec53021_1634_1_215 ec53021_1634_1_177

@[reducible] noncomputable def ec53021_1634_1_301 :
    Nat :=
  Nat.add ec53021_1634_1_204 ec53021_1634_1_193

@[reducible] noncomputable def ec53021_1634_1_302 :
    Nat :=
  Nat.add ec53021_1634_1_199 ec53021_1634_1_197

@[reducible] noncomputable def ec53021_1634_1_303 :
    Nat :=
  Nat.add ec53021_1634_1_185 ec53021_1634_1_207

@[reducible] noncomputable def ec53021_1634_1_304 :
    Nat :=
  ec53021_1634_1_216 ec53021_1634_1_177

@[reducible] noncomputable def ec53021_1634_1_307 :
    Nat :=
  ec53021_1634_1_215 ec53021_1634_1_188

@[reducible] noncomputable def ec53021_1634_1_308 :
    Nat :=
  ec53021_1634_1_216 ec53021_1634_1_188

@[reducible] noncomputable def ec53021_1634_1_309 :
    Nat :=
  ec53021_1634_1_12 ec53021_1634_1_303

@[reducible] noncomputable def ec53021_1634_1_310 :
    Nat :=
  ec53021_1634_1_12 ec53021_1634_1_302

@[reducible] noncomputable def ec53021_1634_1_311 :
    Nat :=
  ec53021_1634_1_13 ec53021_1634_1_301

@[reducible] noncomputable def ec53021_1634_1_312 :
    Nat :=
  ec53021_1634_1_215 ec53021_1634_1_191

@[reducible] noncomputable def ec53021_1634_1_313 :
    Nat :=
  Nat.add ec53021_1634_1_176 ec53021_1634_1_227

@[reducible] noncomputable def ec53021_1634_1_314 :
    Nat :=
  ec53021_1634_1_216 ec53021_1634_1_191

@[reducible] noncomputable def ec53021_1634_1_316 :
    Nat :=
  ec53021_1634_1_216 ec53021_1634_1_196

@[reducible] noncomputable def ec53021_1634_1_317 :
    Nat :=
  ec53021_1634_1_215 ec53021_1634_1_196

@[reducible] noncomputable def ec53021_1634_1_318 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 45311)) ec53021_1634_1_313

theorem ec53021_1634_1_319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec53021_1634_1_39 (ec53021_1634_1_306 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec53021_1634_1_39 (ec53021_1634_1_306 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_39 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4004) ec53021_1634_1_39 (ec53021_1634_1_306 P)

@[reducible] noncomputable def ec53021_1634_1_320 :
    Nat :=
  ec53021_1634_1_216 ec53021_1634_1_205

@[reducible] noncomputable def ec53021_1634_1_321 :
    Nat :=
  Nat.add ec53021_1634_1_200 ec53021_1634_1_218

@[reducible] noncomputable def ec53021_1634_1_322 :
    Nat :=
  Nat.add ec53021_1634_1_214 ec53021_1634_1_203

@[reducible] noncomputable def ec53021_1634_1_323 :
    Nat :=
  ec53021_1634_1_215 ec53021_1634_1_205

theorem ec53021_1634_1_324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec53021_1634_1_39 (ec53021_1634_1_306 P) ec53021_1634_1_39 (ec53021_1634_1_306 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4004) ec53021_1634_1_39 (ec53021_1634_1_306 P)

theorem ec53021_1634_1_326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec53021_1634_1_39 (ec53021_1634_1_306 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec53021_1634_1_39 (ec53021_1634_1_306 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_1634_1_39 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4004) ec53021_1634_1_39 (ec53021_1634_1_306 P)

theorem ec53021_1634_1_327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_325 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_1634_1_325 P)

theorem ec53021_1634_1_328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_325 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_325 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_325 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_1634_1_325 P)

theorem ec53021_1634_1_329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_325 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53021_1634_1_325 P)

@[reducible] noncomputable def ec53021_1634_1_330 :
    Nat :=
  ec53021_1634_1_215 ec53021_1634_1_210

@[reducible] noncomputable def ec53021_1634_1_331 :
    Nat :=
  ec53021_1634_1_216 ec53021_1634_1_210

@[reducible] noncomputable def ec53021_1634_1_332 :
    Nat :=
  ec53021_1634_1_13 ec53021_1634_1_322

@[reducible] noncomputable def ec53021_1634_1_333 :
    Nat :=
  Nat.add ec53021_1634_1_187 ec53021_1634_1_258

@[reducible] noncomputable def ec53021_1634_1_334 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 176)) ec53021_1634_1_333

@[reducible] noncomputable def ec53021_1634_1_336 :
    Nat :=
  Nat.add ec53021_1634_1_189 ec53021_1634_1_282

@[reducible] noncomputable def ec53021_1634_1_337 :
    Nat :=
  Nat.add ec53021_1634_1_240 ec53021_1634_1_239

@[reducible] noncomputable def ec53021_1634_1_338 :
    Nat :=
  Nat.add ec53021_1634_1_246 ec53021_1634_1_237

@[reducible] noncomputable def ec53021_1634_1_339 :
    Nat :=
  Nat.add ec53021_1634_1_242 ec53021_1634_1_244

@[reducible] noncomputable def ec53021_1634_1_340 :
    Nat :=
  Nat.add ec53021_1634_1_236 ec53021_1634_1_256

@[reducible] noncomputable def ec53021_1634_1_341 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3661627387887999)) ec53021_1634_1_338

@[reducible] noncomputable def ec53021_1634_1_342 :
    Nat :=
  Nat.add ec53021_1634_1_247 ec53021_1634_1_253

@[reducible] noncomputable def ec53021_1634_1_343 :
    Nat :=
  Nat.add ec53021_1634_1_261 ec53021_1634_1_241

@[reducible] noncomputable def ec53021_1634_1_344 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 121577471863542)) ec53021_1634_1_340

@[reducible] noncomputable def ec53021_1634_1_345 :
    Nat :=
  Nat.add ec53021_1634_1_263 ec53021_1634_1_235

@[reducible] noncomputable def ec53021_1634_1_346 :
    Nat :=
  Nat.add ec53021_1634_1_245 ec53021_1634_1_260

@[reducible] noncomputable def ec53021_1634_1_347 :
    Nat :=
  ec53021_1634_1_13 ec53021_1634_1_343

@[reducible] noncomputable def ec53021_1634_1_348 :
    Nat :=
  ec53021_1634_1_12 ec53021_1634_1_346

@[reducible] noncomputable def ec53021_1634_1_349 :
    Nat :=
  Nat.add ec53021_1634_1_257 ec53021_1634_1_266

@[reducible] noncomputable def ec53021_1634_1_350 :
    Nat :=
  Nat.add ec53021_1634_1_265 ec53021_1634_1_252

@[reducible] noncomputable def ec53021_1634_1_352 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 14303231983949)) ec53021_1634_1_349

@[reducible] noncomputable def ec53021_1634_1_353 :
    Nat :=
  ec53021_1634_1_9 ec53021_1634_1_350

theorem ec53021_1634_1_354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53021_1634_1_223 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1000) (ec53021_1634_1_132 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec53021_1634_1_223 P) (ec53021_1634_1_132 P) Bool.false (nat_lit 1000) (nat_lit 0) (ec53021_1634_1_217 P)

@[reducible] noncomputable def ec53021_1634_1_355 :
    Nat :=
  Nat.add ec53021_1634_1_264 ec53021_1634_1_271

@[reducible] noncomputable def ec53021_1634_1_356 :
    Nat :=
  Nat.add ec53021_1634_1_290 ec53021_1634_1_237

@[reducible] noncomputable def ec53021_1634_1_357 :
    Nat :=
  ec53021_1634_1_11 ec53021_1634_1_355

@[reducible] noncomputable def ec53021_1634_1_358 :
    Nat :=
  Nat.add ec53021_1634_1_208 ec53021_1634_1_321

@[reducible] noncomputable def ec53021_1634_1_359 :
    Nat :=
  Nat.add ec53021_1634_1_220 ec53021_1634_1_312

@[reducible] noncomputable def ec53021_1634_1_360 :
    Nat :=
  Nat.add ec53021_1634_1_284 ec53021_1634_1_274

@[reducible] noncomputable def ec53021_1634_1_361 :
    Nat :=
  ec53021_1634_1_12 ec53021_1634_1_358

@[reducible] noncomputable def ec53021_1634_1_363 :
    Nat :=
  ec53021_1634_1_9 ec53021_1634_1_359

@[reducible] noncomputable def ec53021_1634_1_364 :
    Nat :=
  Nat.add ec53021_1634_1_277 ec53021_1634_1_288

@[reducible] noncomputable def ec53021_1634_1_365 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2034237439999)) ec53021_1634_1_360

@[reducible] noncomputable def ec53021_1634_1_366 :
    Nat :=
  ec53021_1634_1_5 ec53021_1634_1_364

@[reducible] noncomputable def ec53021_1634_1_367 :
    Nat :=
  Nat.add ec53021_1634_1_289 ec53021_1634_1_286

@[reducible] noncomputable def ec53021_1634_1_368 :
    Nat :=
  Nat.add ec53021_1634_1_291 ec53021_1634_1_285

theorem ec53021_1634_1_369 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_1634_1_32 ec53021_1634_1_206 ec53021_1634_1_3 ec53021_1634_1_96 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec53021_1634_1_32 ec53021_1634_1_206 ec53021_1634_1_3 ec53021_1634_1_151 ec53021_1634_1_96 ec53021_1634_1_234

theorem ec53021_1634_1_370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_1634_1_184 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_1634_1_195 P).1 (ec53021_1634_1_183 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_1634_1_172 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec53021_1634_1_173 P) (ec53021_1634_1_17 P))

@[reducible] noncomputable def ec53021_1634_1_371 :
    Nat :=
  ec53021_1634_1_5 ec53021_1634_1_367

@[reducible] noncomputable def ec53021_1634_1_372 :
    Nat :=
  ec53021_1634_1_5 ec53021_1634_1_368

@[reducible] noncomputable def ec53021_1634_1_373 :
    Nat :=
  Nat.add ec53021_1634_1_276 ec53021_1634_1_307

@[reducible] noncomputable def ec53021_1634_1_374 :
    Nat :=
  Nat.add ec53021_1634_1_283 ec53021_1634_1_300

@[reducible] noncomputable def ec53021_1634_1_375 :
    Nat :=
  ec53021_1634_1_5 ec53021_1634_1_373

@[reducible] noncomputable def ec53021_1634_1_376 :
    Nat :=
  Nat.add ec53021_1634_1_337 ec53021_1634_1_212

@[reducible] noncomputable def ec53021_1634_1_377 :
    Nat :=
  ec53021_1634_1_5 ec53021_1634_1_374

@[reducible] noncomputable def ec53021_1634_1_378 :
    Nat :=
  Nat.add ec53021_1634_1_316 ec53021_1634_1_279

@[reducible] noncomputable def ec53021_1634_1_379 :
    Nat :=
  ec53021_1634_1_13 ec53021_1634_1_376

@[reducible] noncomputable def ec53021_1634_1_381 :
    Nat :=
  Nat.add ec53021_1634_1_219 ec53021_1634_1_339

@[reducible] noncomputable def ec53021_1634_1_382 :
    Nat :=
  ec53021_1634_1_9 ec53021_1634_1_378

@[reducible] noncomputable def ec53021_1634_1_383 :
    Nat :=
  Nat.add ec53021_1634_1_297 ec53021_1634_1_304

@[reducible] noncomputable def ec53021_1634_1_384 :
    Nat :=
  ec53021_1634_1_12 ec53021_1634_1_381

@[reducible] noncomputable def ec53021_1634_1_385 :
    Nat :=
  Nat.add ec53021_1634_1_308 ec53021_1634_1_296

@[reducible] noncomputable def ec53021_1634_1_386 :
    Nat :=
  Nat.add ec53021_1634_1_342 ec53021_1634_1_221

@[reducible] noncomputable def ec53021_1634_1_387 :
    Nat :=
  Nat.add ec53021_1634_1_298 ec53021_1634_1_310

@[reducible] noncomputable def ec53021_1634_1_388 :
    Nat :=
  ec53021_1634_1_5 ec53021_1634_1_385

@[reducible] noncomputable def ec53021_1634_1_389 :
    Nat :=
  ec53021_1634_1_9 ec53021_1634_1_386

@[reducible] noncomputable def ec53021_1634_1_390 :
    Nat :=
  Nat.add ec53021_1634_1_295 ec53021_1634_1_323

@[reducible] noncomputable def ec53021_1634_1_391 :
    Nat :=
  ec53021_1634_1_5 ec53021_1634_1_390

@[reducible] noncomputable def ec53021_1634_1_392 :
    Nat :=
  Nat.add ec53021_1634_1_314 ec53021_1634_1_317

@[reducible] noncomputable def ec53021_1634_1_393 :
    Nat :=
  ec53021_1634_1_9 ec53021_1634_1_392

theorem ec53021_1634_1_395 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_1634_1_44 ec53021_1634_1_251 ec53021_1634_1_2 ec53021_1634_1_101 :=
  ec53021_1634_1_63 ec53021_1634_1_251 ec53021_1634_1_2 ec53021_1634_1_194 ec53021_1634_1_101 ec53021_1634_1_270

@[reducible] noncomputable def ec53021_1634_1_396 :
    Nat :=
  Nat.add ec53021_1634_1_320 ec53021_1634_1_330

@[reducible] noncomputable def ec53021_1634_1_397 :
    Nat :=
  Nat.add ec53021_1634_1_281 ec53021_1634_1_345

@[reducible] noncomputable def ec53021_1634_1_398 :
    Nat :=
  ec53021_1634_1_5 ec53021_1634_1_396

@[reducible] noncomputable def ec53021_1634_1_399 :
    Nat :=
  ec53021_1634_1_11 ec53021_1634_1_397

@[reducible] noncomputable def ec53021_1634_1_400 :
    Nat :=
  Nat.add ec53021_1634_1_309 ec53021_1634_1_336

@[reducible] noncomputable def ec53021_1634_1_402 :
    Nat :=
  Nat.add ec53021_1634_1_318 ec53021_1634_1_347

@[reducible] noncomputable def ec53021_1634_1_403 :
    Nat :=
  Nat.add ec53021_1634_1_348 ec53021_1634_1_334

@[reducible] noncomputable def ec53021_1634_1_404 :
    Nat :=
  Nat.add ec53021_1634_1_331 ec53021_1634_1_356

@[reducible] noncomputable def ec53021_1634_1_405 :
    Nat :=
  Nat.add ec53021_1634_1_311 ec53021_1634_1_361

@[reducible] noncomputable def ec53021_1634_1_406 :
    Nat :=
  ec53021_1634_1_5 ec53021_1634_1_404

@[reducible] noncomputable def ec53021_1634_1_408 :
    Nat :=
  Nat.add ec53021_1634_1_383 ec53021_1634_1_293

@[reducible] noncomputable def ec53021_1634_1_409 :
    Nat :=
  ec53021_1634_1_5 ec53021_1634_1_408

@[reducible] noncomputable def ec53021_1634_1_410 :
    Nat :=
  Nat.add ec53021_1634_1_398 ec53021_1634_1_250

@[reducible] noncomputable def ec53021_1634_1_412 :
    Nat :=
  Nat.add ec53021_1634_1_332 ec53021_1634_1_379

theorem ec53021_1634_1_413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec53021_1634_1_39 (ec53021_1634_1_306 P)) (ec53021_1634_1_132 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_39 ec53021_1634_1_14) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_319 P ec53021_1634_1_14 (ec53021_1634_1_132 P) (ec53021_1634_1_248 P) (ec53021_1634_1_324 P)

theorem ec53021_1634_1_414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec53021_1634_1_39 (ec53021_1634_1_306 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_1634_1_132 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_1634_1_39 ec53021_1634_1_14) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_326 P ec53021_1634_1_14 (ec53021_1634_1_132 P) (ec53021_1634_1_248 P) (ec53021_1634_1_324 P)

theorem ec53021_1634_1_415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec53021_1634_1_39 (ec53021_1634_1_306 P) ec53021_1634_1_14 (ec53021_1634_1_248 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4004) ec53021_1634_1_39 (ec53021_1634_1_306 P) ec53021_1634_1_14 (ec53021_1634_1_132 P) (ec53021_1634_1_248 P) (ec53021_1634_1_324 P)

@[reducible] noncomputable def ec53021_1634_1_417 :
    Nat :=
  Nat.add ec53021_1634_1_357 ec53021_1634_1_365

@[reducible] noncomputable def ec53021_1634_1_418 :
    Nat :=
  Nat.add ec53021_1634_1_389 ec53021_1634_1_341

@[reducible] noncomputable def ec53021_1634_1_420 :
    Nat :=
  Nat.add ec53021_1634_1_375 ec53021_1634_1_363

@[reducible] noncomputable def ec53021_1634_1_421 :
    Nat :=
  Nat.add ec53021_1634_1_372 ec53021_1634_1_366

@[reducible] noncomputable def ec53021_1634_1_423 :
    Nat :=
  Nat.add ec53021_1634_1_352 ec53021_1634_1_393

@[reducible] noncomputable def ec53021_1634_1_426 :
    Nat :=
  Nat.add ec53021_1634_1_399 ec53021_1634_1_382

@[reducible] noncomputable def ec53021_1634_1_428 :
    Nat :=
  Nat.add ec53021_1634_1_384 ec53021_1634_1_402

@[reducible] noncomputable def ec53021_1634_1_430 :
    Nat :=
  Nat.add ec53021_1634_1_344 ec53021_1634_1_417

theorem ec53021_1634_1_432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec53021_1634_1_39 (ec53021_1634_1_306 P)) (ec53021_1634_1_223 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_39 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_319 P (nat_lit 1) (ec53021_1634_1_223 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec53021_1634_1_415 P)

theorem ec53021_1634_1_433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec53021_1634_1_39 (ec53021_1634_1_306 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_1634_1_223 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_1634_1_39 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_326 P (nat_lit 1) (ec53021_1634_1_223 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec53021_1634_1_415 P)

@[reducible] noncomputable def ec53021_1634_1_435 :
    Nat :=
  Nat.add ec53021_1634_1_387 ec53021_1634_1_412

@[reducible] noncomputable def ec53021_1634_1_436 :
    Nat :=
  Nat.add ec53021_1634_1_353 ec53021_1634_1_423

@[reducible] noncomputable def ec53021_1634_1_437 :
    Nat :=
  Nat.add ec53021_1634_1_371 ec53021_1634_1_421

@[reducible] noncomputable def ec53021_1634_1_438 :
    Nat :=
  Nat.add ec53021_1634_1_403 ec53021_1634_1_405

theorem ec53021_1634_1_439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1851792) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1851792) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_158 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P)

theorem ec53021_1634_1_440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1851792) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1851792) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_1634_1_158 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P)

theorem ec53021_1634_1_442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P) ec53021_1634_1_158 (ec53021_1634_1_434 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P)

theorem ec53021_1634_1_443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1851792) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1851792) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1851792) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P)

theorem ec53021_1634_1_444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_441 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_441 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_441 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_1634_1_441 P)

theorem ec53021_1634_1_445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_441 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_441 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_1634_1_441 P)

theorem ec53021_1634_1_446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_441 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_441 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_1634_1_441 P)

theorem ec53021_1634_1_447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_441 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_441 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_1634_1_441 P)

theorem ec53021_1634_1_448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_441 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_441 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_1634_1_441 P)

theorem ec53021_1634_1_449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_1634_1_441 P)

theorem ec53021_1634_1_450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_441 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_441 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_1634_1_441 P)

theorem ec53021_1634_1_451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_441 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_441 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_1634_1_441 P)

theorem ec53021_1634_1_452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_1634_1_441 P)

@[reducible] noncomputable def ec53021_1634_1_453 :
    Nat :=
  Nat.add ec53021_1634_1_388 ec53021_1634_1_420

@[reducible] noncomputable def ec53021_1634_1_454 :
    Nat :=
  Nat.add ec53021_1634_1_409 ec53021_1634_1_406

@[reducible] noncomputable def ec53021_1634_1_456 :
    Nat :=
  Nat.add ec53021_1634_1_377 ec53021_1634_1_426

theorem ec53021_1634_1_457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_441 P) ec53021_1634_1_19 ec53021_1634_1_254 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_441 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53021_1634_1_19) (Nat.mul n ec53021_1634_1_254) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_451 P ec53021_1634_1_19 ec53021_1634_1_254

@[reducible] noncomputable def ec53021_1634_1_460 :
    Nat :=
  Nat.add ec53021_1634_1_400 ec53021_1634_1_435

@[reducible] noncomputable def ec53021_1634_1_461 :
    Nat :=
  Nat.add ec53021_1634_1_410 ec53021_1634_1_430

@[reducible] noncomputable def ec53021_1634_1_462 :
    Nat :=
  Nat.add ec53021_1634_1_391 ec53021_1634_1_454

@[reducible] noncomputable def ec53021_1634_1_464 :
    Nat :=
  Nat.add ec53021_1634_1_418 ec53021_1634_1_436

@[reducible] noncomputable def ec53021_1634_1_467 :
    Nat :=
  Nat.add ec53021_1634_1_428 ec53021_1634_1_438

@[reducible] noncomputable def ec53021_1634_1_468 :
    Nat :=
  Nat.add ec53021_1634_1_437 ec53021_1634_1_453

@[reducible] noncomputable def ec53021_1634_1_469 :
    Nat :=
  Nat.add ec53021_1634_1_456 ec53021_1634_1_462

theorem ec53021_1634_1_470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P)) ec53021_1634_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_158 ec53021_1634_1_152) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_439 P ec53021_1634_1_152 ec53021_1634_1_19 (ec53021_1634_1_429 P) (ec53021_1634_1_442 P)

theorem ec53021_1634_1_471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P) ec53021_1634_1_152 (ec53021_1634_1_429 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_443 P ec53021_1634_1_152 ec53021_1634_1_19 (ec53021_1634_1_429 P) (ec53021_1634_1_442 P)

theorem ec53021_1634_1_472 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_1634_1_151 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec53021_1634_1_32 ec53021_1634_1_206 (Nat.add ec53021_1634_1_103 ec53021_1634_1_118) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_1634_1_151 (nat_lit 0) (ec53021_1634_1_50 ec53021_1634_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53021_1634_1_229) (ec53021_1634_1_232 ec53021_1634_1_3 ec53021_1634_1_151 ec53021_1634_1_96 ec53021_1634_1_234) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_1634_1_229 ec53021_1634_1_103 ec53021_1634_1_118 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_1634_1_229 ec53021_1634_1_83 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_1634_1_229 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_1634_1_48 (nat_lit 0) ec53021_1634_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53021_1634_1_229) (ec53021_1634_1_230 (nat_lit 1) ec53021_1634_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53021_1634_1_369) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_1634_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec53021_1634_1_48) ec53021_1634_1_151 ec53021_1634_1_81 ec53021_1634_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_1634_1_229 ec53021_1634_1_48 ec53021_1634_1_64 (nat_lit 1000000) (ec53021_1634_1_232 (nat_lit 1) ec53021_1634_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53021_1634_1_369)) (ec53021_1634_1_230 ec53021_1634_1_3 ec53021_1634_1_151 ec53021_1634_1_96 ec53021_1634_1_234) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53021_1634_1_151 ec53021_1634_1_48 Bool.false (nat_lit 1000000) (nat_lit 0) ec53021_1634_1_147)))

theorem ec53021_1634_1_473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_1634_1_46 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_1634_1_151 (ec53021_1634_1_46 P) ec53021_1634_1_472 (ec53021_1634_1_163 P)

theorem ec53021_1634_1_474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_1634_1_0 P) ec53021_1634_1_36) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_1634_1_110 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_1634_1_46 P) (ec53021_1634_1_0 P) (ec53021_1634_1_473 P) (ec53021_1634_1_8 P))

@[reducible] noncomputable def ec53021_1634_1_475 :
    Nat :=
  Nat.add ec53021_1634_1_461 ec53021_1634_1_468

theorem ec53021_1634_1_476 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_1634_1_194 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec53021_1634_1_44 ec53021_1634_1_251 (ec53021_1634_1_108 ec53021_1634_1_121) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_1634_1_194 (nat_lit 0) ec53021_1634_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53021_1634_1_269) (ec53021_1634_1_268 ec53021_1634_1_2 ec53021_1634_1_194 ec53021_1634_1_101 ec53021_1634_1_270) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_1634_1_269 ec53021_1634_1_105 ec53021_1634_1_121 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_1634_1_269 ec53021_1634_1_88 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_1634_1_269 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_1634_1_48 (nat_lit 0) ec53021_1634_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53021_1634_1_269) (ec53021_1634_1_272 (nat_lit 1) ec53021_1634_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec53021_1634_1_395) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_1634_1_269 ec53021_1634_1_79 ec53021_1634_1_194 ec53021_1634_1_92 ec53021_1634_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_1634_1_269 ec53021_1634_1_48 ec53021_1634_1_72 (nat_lit 10000000000) (ec53021_1634_1_268 (nat_lit 1) ec53021_1634_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec53021_1634_1_395)) (ec53021_1634_1_272 ec53021_1634_1_2 ec53021_1634_1_194 ec53021_1634_1_101 ec53021_1634_1_270) ec53021_1634_1_299))

@[reducible] noncomputable def ec53021_1634_1_477 :
    Nat :=
  Nat.add ec53021_1634_1_464 ec53021_1634_1_469

theorem ec53021_1634_1_478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P) ec53021_1634_1_146 (ec53021_1634_1_427 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_443 P ec53021_1634_1_146 ec53021_1634_1_18 (ec53021_1634_1_427 P) (ec53021_1634_1_471 P)

theorem ec53021_1634_1_479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P) ec53021_1634_1_135 (ec53021_1634_1_424 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_443 P ec53021_1634_1_135 ec53021_1634_1_21 (ec53021_1634_1_424 P) (ec53021_1634_1_478 P)

theorem ec53021_1634_1_480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P) ec53021_1634_1_127 (ec53021_1634_1_422 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_443 P ec53021_1634_1_127 ec53021_1634_1_22 (ec53021_1634_1_422 P) (ec53021_1634_1_479 P)

theorem ec53021_1634_1_481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P)) ec53021_1634_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_158 ec53021_1634_1_127) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_439 P ec53021_1634_1_127 ec53021_1634_1_22 (ec53021_1634_1_422 P) (ec53021_1634_1_479 P)

theorem ec53021_1634_1_482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P) ec53021_1634_1_116 (ec53021_1634_1_416 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_443 P ec53021_1634_1_116 ec53021_1634_1_23 (ec53021_1634_1_416 P) (ec53021_1634_1_480 P)

theorem ec53021_1634_1_483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P) ec53021_1634_1_112 (ec53021_1634_1_411 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_443 P ec53021_1634_1_112 ec53021_1634_1_26 (ec53021_1634_1_411 P) (ec53021_1634_1_482 P)

theorem ec53021_1634_1_484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P) ec53021_1634_1_106 (ec53021_1634_1_394 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_443 P ec53021_1634_1_106 (ec53021_1634_1_233 P) (ec53021_1634_1_394 P) (ec53021_1634_1_483 P)

theorem ec53021_1634_1_485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P) ec53021_1634_1_95 (ec53021_1634_1_351 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_443 P ec53021_1634_1_95 ec53021_1634_1_202 (ec53021_1634_1_351 P) (ec53021_1634_1_484 P)

theorem ec53021_1634_1_486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P) ec53021_1634_1_91 (ec53021_1634_1_315 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_443 P ec53021_1634_1_91 (ec53021_1634_1_143 P) (ec53021_1634_1_315 P) (ec53021_1634_1_485 P)

theorem ec53021_1634_1_487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P)) (ec53021_1634_1_45 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_158 ec53021_1634_1_61) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_439 P ec53021_1634_1_61 (ec53021_1634_1_45 P) (ec53021_1634_1_287 P) (ec53021_1634_1_486 P)

theorem ec53021_1634_1_488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P) ec53021_1634_1_61 (ec53021_1634_1_287 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_443 P ec53021_1634_1_61 (ec53021_1634_1_45 P) (ec53021_1634_1_287 P) (ec53021_1634_1_486 P)

theorem ec53021_1634_1_489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P) ec53021_1634_1_37 ec53021_1634_1_198 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_443 P ec53021_1634_1_37 (ec53021_1634_1_139 P) ec53021_1634_1_198 (ec53021_1634_1_488 P)

theorem ec53021_1634_1_490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P) ec53021_1634_1_1 ec53021_1634_1_97 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_443 P ec53021_1634_1_1 ec53021_1634_1_134 ec53021_1634_1_97 (ec53021_1634_1_489 P)

theorem ec53021_1634_1_491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_1634_1_134) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_1634_1_158 ec53021_1634_1_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_440 P ec53021_1634_1_1 ec53021_1634_1_134 ec53021_1634_1_97 (ec53021_1634_1_489 P)

theorem ec53021_1634_1_492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) ec53021_1634_1_282 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_189 ec53021_1634_1_282) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_452 P ec53021_1634_1_189 ec53021_1634_1_282 Bool.true Bool.false (ec53021_1634_1_449 P ec53021_1634_1_179 Bool.true (nat_lit 150449) (ec53021_1634_1_447 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_1634_1_48 (nat_lit 0) ec53021_1634_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_1634_1_441 P)) (ec53021_1634_1_439 P (nat_lit 1) ec53021_1634_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1851792)) (ec53021_1634_1_490 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec53021_1634_1_493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_1634_1_134) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_1634_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_187 ec53021_1634_1_258) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_446 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_1634_1_134) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_1634_1_19) ec53021_1634_1_187 ec53021_1634_1_258 (ec53021_1634_1_450 P ec53021_1634_1_134 ec53021_1634_1_176 (nat_lit 594) (ec53021_1634_1_491 P)) (ec53021_1634_1_457 P (nat_lit 256) (ec53021_1634_1_470 P))

theorem ec53021_1634_1_494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_187 ec53021_1634_1_258) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_493 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec53021_1634_1_495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_1634_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_1634_1_57 ec53021_1634_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_219 ec53021_1634_1_339) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_448 P ec53021_1634_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_1634_1_57 ec53021_1634_1_18) ec53021_1634_1_219 ec53021_1634_1_339 (ec53021_1634_1_440 P ec53021_1634_1_116 ec53021_1634_1_23 (ec53021_1634_1_416 P) (ec53021_1634_1_480 P)) (ec53021_1634_1_444 P ec53021_1634_1_57 ec53021_1634_1_18 ec53021_1634_1_242 ec53021_1634_1_244 (ec53021_1634_1_451 P ec53021_1634_1_22 ec53021_1634_1_227 (nat_lit 3) (ec53021_1634_1_481 P)) (ec53021_1634_1_439 P ec53021_1634_1_146 ec53021_1634_1_18 (ec53021_1634_1_427 P) (ec53021_1634_1_471 P)))

theorem ec53021_1634_1_496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_219 ec53021_1634_1_339) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_495 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec53021_1634_1_497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.mul (Nat.succ (nat_lit 176)) ec53021_1634_1_333) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_449 P ec53021_1634_1_333 Bool.false (nat_lit 176) (ec53021_1634_1_494 P)

theorem ec53021_1634_1_498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_441 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_1634_1_143 P) ec53021_1634_1_23) (Nat.add ec53021_1634_1_200 ec53021_1634_1_218) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_444 P (ec53021_1634_1_143 P) ec53021_1634_1_23 ec53021_1634_1_200 ec53021_1634_1_218 (ec53021_1634_1_439 P ec53021_1634_1_91 (ec53021_1634_1_143 P) (ec53021_1634_1_315 P) (ec53021_1634_1_485 P)) (ec53021_1634_1_439 P ec53021_1634_1_116 ec53021_1634_1_23 (ec53021_1634_1_416 P) (ec53021_1634_1_480 P))

theorem ec53021_1634_1_499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_1634_1_202 ec53021_1634_1_26 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_214 ec53021_1634_1_203) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_445 P ec53021_1634_1_26 ec53021_1634_1_202 ec53021_1634_1_214 ec53021_1634_1_203 (ec53021_1634_1_440 P ec53021_1634_1_112 ec53021_1634_1_26 (ec53021_1634_1_411 P) (ec53021_1634_1_482 P)) (ec53021_1634_1_439 P ec53021_1634_1_95 ec53021_1634_1_202 (ec53021_1634_1_351 P) (ec53021_1634_1_484 P))

theorem ec53021_1634_1_500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_214 ec53021_1634_1_203) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_499 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec53021_1634_1_194 Bool.false (nat_lit 10000000000) (nat_lit 1) ec53021_1634_1_168)

theorem ec53021_1634_1_501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_1634_1_381) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_449 P ec53021_1634_1_381 Bool.false (nat_lit 255) (ec53021_1634_1_496 P)

theorem ec53021_1634_1_502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.mul (Nat.succ (nat_lit 4607)) ec53021_1634_1_322) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_449 P ec53021_1634_1_322 Bool.false (nat_lit 4607) (ec53021_1634_1_500 P)

theorem ec53021_1634_1_503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_1634_1_22 ec53021_1634_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_176 ec53021_1634_1_227) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_445 P ec53021_1634_1_134 ec53021_1634_1_22 ec53021_1634_1_176 ec53021_1634_1_227 (ec53021_1634_1_491 P) (ec53021_1634_1_481 P)

theorem ec53021_1634_1_504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_176 ec53021_1634_1_227) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_503 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec53021_1634_1_505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.mul (Nat.succ (nat_lit 45311)) ec53021_1634_1_313) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_449 P ec53021_1634_1_313 Bool.false (nat_lit 45311) (ec53021_1634_1_504 P)

theorem ec53021_1634_1_506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) ec53021_1634_1_402 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_384 ec53021_1634_1_402) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_452 P ec53021_1634_1_384 ec53021_1634_1_402 Bool.false Bool.false (ec53021_1634_1_501 P)

theorem ec53021_1634_1_507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_1634_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_1634_1_54 ec53021_1634_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_337 ec53021_1634_1_212) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_445 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_1634_1_54 ec53021_1634_1_21) ec53021_1634_1_26 ec53021_1634_1_337 ec53021_1634_1_212 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_1634_1_441 P) ec53021_1634_1_54 ec53021_1634_1_21 ec53021_1634_1_240 ec53021_1634_1_239 (ec53021_1634_1_450 P ec53021_1634_1_22 ec53021_1634_1_225 (nat_lit 10) (ec53021_1634_1_440 P ec53021_1634_1_127 ec53021_1634_1_22 (ec53021_1634_1_422 P) (ec53021_1634_1_479 P))) (ec53021_1634_1_440 P ec53021_1634_1_135 ec53021_1634_1_21 (ec53021_1634_1_424 P) (ec53021_1634_1_478 P))) (ec53021_1634_1_439 P ec53021_1634_1_112 ec53021_1634_1_26 (ec53021_1634_1_411 P) (ec53021_1634_1_482 P))

theorem ec53021_1634_1_508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_337 ec53021_1634_1_212) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_507 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec53021_1634_1_509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) ec53021_1634_1_379 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_332 ec53021_1634_1_379) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_452 P ec53021_1634_1_332 ec53021_1634_1_379 Bool.false Bool.false (ec53021_1634_1_502 P)

theorem ec53021_1634_1_510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) ec53021_1634_1_347 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_318 ec53021_1634_1_347) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_452 P ec53021_1634_1_318 ec53021_1634_1_347 Bool.false Bool.false (ec53021_1634_1_505 P)

theorem ec53021_1634_1_511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.mul (Nat.succ (nat_lit 4607)) ec53021_1634_1_376) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_449 P ec53021_1634_1_376 Bool.false (nat_lit 4607) (ec53021_1634_1_508 P)

theorem ec53021_1634_1_512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec53021_1634_1_139 P) (ec53021_1634_1_233 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_185 ec53021_1634_1_207) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_447 P (ec53021_1634_1_139 P) (ec53021_1634_1_233 P) ec53021_1634_1_185 ec53021_1634_1_207 (ec53021_1634_1_440 P ec53021_1634_1_37 (ec53021_1634_1_139 P) ec53021_1634_1_198 (ec53021_1634_1_488 P)) (ec53021_1634_1_439 P ec53021_1634_1_106 (ec53021_1634_1_233 P) (ec53021_1634_1_394 P) (ec53021_1634_1_483 P))

theorem ec53021_1634_1_513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec53021_1634_1_202 (ec53021_1634_1_45 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_204 ec53021_1634_1_193) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_446 P ec53021_1634_1_202 (ec53021_1634_1_45 P) ec53021_1634_1_204 ec53021_1634_1_193 (ec53021_1634_1_440 P ec53021_1634_1_95 ec53021_1634_1_202 (ec53021_1634_1_351 P) (ec53021_1634_1_484 P)) (ec53021_1634_1_487 P)

theorem ec53021_1634_1_514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_1634_1_143 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 196) (ec53021_1634_1_45 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_199 ec53021_1634_1_197) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_448 P (ec53021_1634_1_143 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 196) (ec53021_1634_1_45 P)) ec53021_1634_1_199 ec53021_1634_1_197 (ec53021_1634_1_440 P ec53021_1634_1_91 (ec53021_1634_1_143 P) (ec53021_1634_1_315 P) (ec53021_1634_1_485 P)) (ec53021_1634_1_451 P (ec53021_1634_1_45 P) ec53021_1634_1_193 (nat_lit 196) (ec53021_1634_1_487 P))

theorem ec53021_1634_1_515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_199 ec53021_1634_1_197) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_514 P (ec53021_1634_1_111 P).2.1

theorem ec53021_1634_1_516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_1634_1_302) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_449 P ec53021_1634_1_302 Bool.false (nat_lit 255) (ec53021_1634_1_515 P)

theorem ec53021_1634_1_517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_204 ec53021_1634_1_193) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_513 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec53021_1634_1_194 (ec53021_1634_1_0 P) (ec53021_1634_1_4 P) ec53021_1634_1_476)

theorem ec53021_1634_1_518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_1634_1_139 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec53021_1634_1_45 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_201 ec53021_1634_1_186) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_445 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec53021_1634_1_45 P)) (ec53021_1634_1_139 P) ec53021_1634_1_201 ec53021_1634_1_186 (ec53021_1634_1_450 P (ec53021_1634_1_45 P) ec53021_1634_1_192 (nat_lit 214) (ec53021_1634_1_440 P ec53021_1634_1_61 (ec53021_1634_1_45 P) (ec53021_1634_1_287 P) (ec53021_1634_1_486 P))) (ec53021_1634_1_439 P ec53021_1634_1_37 (ec53021_1634_1_139 P) ec53021_1634_1_198 (ec53021_1634_1_488 P))

theorem ec53021_1634_1_519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_201 ec53021_1634_1_186) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_518 P (ec53021_1634_1_109 P).2.1

theorem ec53021_1634_1_520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.mul (Nat.succ (nat_lit 4607)) ec53021_1634_1_301) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_449 P ec53021_1634_1_301 Bool.false (nat_lit 4607) (ec53021_1634_1_517 P)

theorem ec53021_1634_1_521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_1634_1_294) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_449 P ec53021_1634_1_294 Bool.false (nat_lit 255) (ec53021_1634_1_519 P)

theorem ec53021_1634_1_522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) ec53021_1634_1_361 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_311 ec53021_1634_1_361) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_452 P ec53021_1634_1_311 ec53021_1634_1_361 Bool.false Bool.false (ec53021_1634_1_520 P)

theorem ec53021_1634_1_523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_348 ec53021_1634_1_334) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_452 P ec53021_1634_1_348 ec53021_1634_1_334 Bool.false Bool.false (ec53021_1634_1_449 P ec53021_1634_1_346 Bool.false (nat_lit 255) (ec53021_1634_1_448 P ec53021_1634_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec53021_1634_1_19) ec53021_1634_1_245 ec53021_1634_1_260 (ec53021_1634_1_440 P ec53021_1634_1_146 ec53021_1634_1_18 (ec53021_1634_1_427 P) (ec53021_1634_1_471 P)) (ec53021_1634_1_457 P (nat_lit 3) (ec53021_1634_1_470 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 125) (nat_lit 3) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))) (ec53021_1634_1_497 P)

theorem ec53021_1634_1_524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) ec53021_1634_1_310 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_298 ec53021_1634_1_310) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_452 P ec53021_1634_1_298 ec53021_1634_1_310 Bool.false Bool.false (ec53021_1634_1_521 P)

theorem ec53021_1634_1_525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_1634_1_134 ec53021_1634_1_48 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_170 ec53021_1634_1_180) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_445 P ec53021_1634_1_48 ec53021_1634_1_134 ec53021_1634_1_170 ec53021_1634_1_180 (ec53021_1634_1_440 P (nat_lit 1) ec53021_1634_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1851792)) (ec53021_1634_1_490 P)) (ec53021_1634_1_439 P ec53021_1634_1_1 ec53021_1634_1_134 ec53021_1634_1_97 (ec53021_1634_1_489 P))

theorem ec53021_1634_1_526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_170 ec53021_1634_1_180) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_525 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53021_1634_1_134 ec53021_1634_1_48 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

theorem ec53021_1634_1_527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_1634_1_233 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_1634_1_143 P) ec53021_1634_1_23) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_208 ec53021_1634_1_321) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_448 P (ec53021_1634_1_233 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_1634_1_143 P) ec53021_1634_1_23) ec53021_1634_1_208 ec53021_1634_1_321 (ec53021_1634_1_440 P ec53021_1634_1_106 (ec53021_1634_1_233 P) (ec53021_1634_1_394 P) (ec53021_1634_1_483 P)) (ec53021_1634_1_498 P)

theorem ec53021_1634_1_528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.mul (Nat.succ (nat_lit 150449)) ec53021_1634_1_275) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_449 P ec53021_1634_1_275 Bool.false (nat_lit 150449) (ec53021_1634_1_526 P)

theorem ec53021_1634_1_529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) ec53021_1634_1_405 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_403 ec53021_1634_1_405) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_452 P ec53021_1634_1_403 ec53021_1634_1_405 Bool.false Bool.false (ec53021_1634_1_523 P)

theorem ec53021_1634_1_530 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_318 ec53021_1634_1_347) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_510 P (ec53021_1634_1_449 P ec53021_1634_1_343 Bool.false (nat_lit 4607) (ec53021_1634_1_445 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec53021_1634_1_19) ec53021_1634_1_21 ec53021_1634_1_261 ec53021_1634_1_241 (ec53021_1634_1_450 P ec53021_1634_1_19 ec53021_1634_1_255 (nat_lit 10) (ec53021_1634_1_440 P ec53021_1634_1_152 ec53021_1634_1_19 (ec53021_1634_1_429 P) (ec53021_1634_1_442 P))) (ec53021_1634_1_439 P ec53021_1634_1_135 ec53021_1634_1_21 (ec53021_1634_1_424 P) (ec53021_1634_1_478 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))))

theorem ec53021_1634_1_531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_332 ec53021_1634_1_379) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_509 P (ec53021_1634_1_511 P)

theorem ec53021_1634_1_532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_189 ec53021_1634_1_282) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_492 P (ec53021_1634_1_528 P)

theorem ec53021_1634_1_533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_384 ec53021_1634_1_402) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_506 P (ec53021_1634_1_530 P)

theorem ec53021_1634_1_534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_298 ec53021_1634_1_310) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_524 P (ec53021_1634_1_516 P)

theorem ec53021_1634_1_535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) ec53021_1634_1_438 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_428 ec53021_1634_1_438) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_452 P ec53021_1634_1_428 ec53021_1634_1_438 Bool.false Bool.false (ec53021_1634_1_533 P)

theorem ec53021_1634_1_536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) ec53021_1634_1_412 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_387 ec53021_1634_1_412) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_452 P ec53021_1634_1_387 ec53021_1634_1_412 Bool.false Bool.false (ec53021_1634_1_534 P)

theorem ec53021_1634_1_537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_441 P) (Nat.add ec53021_1634_1_387 ec53021_1634_1_412) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_536 P (ec53021_1634_1_531 P)

theorem ec53021_1634_1_538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (@LE.le.{0} Real Real.instLE (ec53021_1634_1_223 P) (ec53021_1634_1_129 P)) → @LT.lt.{0} Real Real.instLT (ec53021_1634_1_129 P) (ec53021_1634_1_223 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (@LE.le.{0} Real Real.instLE (ec53021_1634_1_223 P) (ec53021_1634_1_129 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53021_1634_1_223 P) (ec53021_1634_1_129 P) h

theorem ec53021_1634_1_539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (@LE.le.{0} Real Real.instLE (ec53021_1634_1_223 P) (ec53021_1634_1_129 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (@LE.le.{0} Real Real.instLE (ec53021_1634_1_223 P) (ec53021_1634_1_129 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1851792) ec53021_1634_1_158 (ec53021_1634_1_434 P) (Nat.add ec53021_1634_1_460 ec53021_1634_1_467) (ec53021_1634_1_452 P ec53021_1634_1_460 ec53021_1634_1_467 Bool.true Bool.false (ec53021_1634_1_452 P ec53021_1634_1_400 ec53021_1634_1_435 Bool.true Bool.false (ec53021_1634_1_452 P ec53021_1634_1_309 ec53021_1634_1_336 Bool.true Bool.true (ec53021_1634_1_449 P ec53021_1634_1_303 Bool.true (nat_lit 255) (ec53021_1634_1_512 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec53021_1634_1_129 P) (ec53021_1634_1_223 P) (ec53021_1634_1_538 P h) ((ec53021_1634_1_109 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_1634_1_194 (ec53021_1634_1_0 P) ec53021_1634_1_476 (ec53021_1634_1_4 P)))))) (ec53021_1634_1_532 P)) (ec53021_1634_1_537 P)) (ec53021_1634_1_535 P (ec53021_1634_1_529 P (ec53021_1634_1_522 P (ec53021_1634_1_449 P ec53021_1634_1_358 Bool.false (nat_lit 255) (ec53021_1634_1_527 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec53021_1634_1_223 P) (ec53021_1634_1_132 P) Bool.false (nat_lit 1000) (nat_lit 1) (ec53021_1634_1_217 P) (@Eq.refl.{1} Bool Bool.true)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4004) ec53021_1634_1_39 (ec53021_1634_1_306 P) (Nat.add ec53021_1634_1_90 ec53021_1634_1_128) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_1634_1_132 P) (nat_lit 0) ec53021_1634_1_82 (ec53021_1634_1_329 P) (ec53021_1634_1_414 P) (nat_lit 999) (@Eq.refl.{1} Bool Bool.true) (ec53021_1634_1_328 P ec53021_1634_1_90 ec53021_1634_1_128 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_1634_1_325 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_1634_1_223 P) (nat_lit 0) ec53021_1634_1_69 (ec53021_1634_1_327 P) (ec53021_1634_1_432 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_1634_1_129 P) (ec53021_1634_1_223 P) (ec53021_1634_1_27 P ec53021_1634_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 107))).1 (ec53021_1634_1_538 P h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_1634_1_325 P) (ec53021_1634_1_223 P) (ec53021_1634_1_144 P) ec53021_1634_1_66 ec53021_1634_1_102 (ec53021_1634_1_433 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_1634_1_325 P) (ec53021_1634_1_132 P) ec53021_1634_1_93 (nat_lit 1000) (ec53021_1634_1_413 P)) (ec53021_1634_1_354 P))))))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec53021_1634_1_540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec53021_1634_1_223 P) (ec53021_1634_1_129 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec53021_1634_1_223 P) (ec53021_1634_1_129 P)) (ec53021_1634_1_539 P)

theorem ec53021_1634_1_541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT ec53021_1634_1_51 (ec53021_1634_1_223 P)) (@LE.le.{0} Real Real.instLE (ec53021_1634_1_223 P) (ec53021_1634_1_129 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @And.intro (@LT.lt.{0} Real Real.instLT ec53021_1634_1_51 (ec53021_1634_1_223 P)) (@LE.le.{0} Real Real.instLE (ec53021_1634_1_223 P) (ec53021_1634_1_129 P)) (@Classical.byContradiction (@LT.lt.{0} Real Real.instLT ec53021_1634_1_51 (ec53021_1634_1_223 P)) fun (h : Not (@LT.lt.{0} Real Real.instLT ec53021_1634_1_51 (ec53021_1634_1_223 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 40000000004) ec53021_1634_1_44 (ec53021_1634_1_125 P) (Nat.add ec53021_1634_1_121 ec53021_1634_1_148) (ec53021_1634_1_159 P ec53021_1634_1_121 ec53021_1634_1_148 Bool.false Bool.true (ec53021_1634_1_162 P ec53021_1634_1_79 (ec53021_1634_1_0 P) ec53021_1634_1_92 ec53021_1634_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_1634_1_156 P) ec53021_1634_1_48 ec53021_1634_1_72 (nat_lit 10000000000) (ec53021_1634_1_153 P (nat_lit 1) ec53021_1634_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) (ec53021_1634_1_292 P))) (ec53021_1634_1_154 P ec53021_1634_1_2 (ec53021_1634_1_0 P) ec53021_1634_1_101 (ec53021_1634_1_157 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec53021_1634_1_79 ec53021_1634_1_194 (ec53021_1634_1_0 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53021_1634_1_194 ec53021_1634_1_79 ec53021_1634_1_299) (ec53021_1634_1_4 P))) (ec53021_1634_1_159 P ec53021_1634_1_105 ec53021_1634_1_98 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_1634_1_156 P) ec53021_1634_1_88 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_1634_1_156 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_1634_1_48 (nat_lit 0) ec53021_1634_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_1634_1_156 P)) (ec53021_1634_1_154 P (nat_lit 1) ec53021_1634_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) (ec53021_1634_1_292 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53021_1634_1_162 P (ec53021_1634_1_0 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_1634_1_87 (nat_lit 0) (ec53021_1634_1_153 P ec53021_1634_1_2 (ec53021_1634_1_0 P) ec53021_1634_1_101 (ec53021_1634_1_157 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53021_1634_1_156 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_1634_1_0 P) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_1634_1_0 P)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_1634_1_132 P) (ec53021_1634_1_111 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4004) ec53021_1634_1_39 (ec53021_1634_1_306 P) (Nat.add ec53021_1634_1_89 ec53021_1634_1_117) (ec53021_1634_1_132 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_1634_1_93 (nat_lit 0) (ec53021_1634_1_413 P) (ec53021_1634_1_327 P) (nat_lit 999) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec53021_1634_1_328 P ec53021_1634_1_89 ec53021_1634_1_117 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_1634_1_325 P) (ec53021_1634_1_223 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_1634_1_66 (nat_lit 0) (ec53021_1634_1_433 P) (ec53021_1634_1_329 P) (ec53021_1634_1_75 (ec53021_1634_1_223 P) h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_1634_1_325 P) (ec53021_1634_1_144 P) (ec53021_1634_1_223 P) ec53021_1634_1_100 ec53021_1634_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_1634_1_325 P) (ec53021_1634_1_132 P) ec53021_1634_1_82 (nat_lit 1000) (ec53021_1634_1_414 P)) (ec53021_1634_1_432 P) (ec53021_1634_1_354 P))))))))) (@Eq.refl.{1} Bool Bool.true)) (ec53021_1634_1_540 P)

theorem ec53021_1634_1_542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_1634_1_51 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @And.left (@LT.lt.{0} Real Real.instLT ec53021_1634_1_51 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P)) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P) (ec53021_1634_1_129 P)) (ec53021_1634_1_541 P)

theorem ec53021_1634_1_543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P) (ec53021_1634_1_129 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @And.right (@LT.lt.{0} Real Real.instLT ec53021_1634_1_51 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P)) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P) (ec53021_1634_1_129 P)) (ec53021_1634_1_541 P)

theorem ec53021_1634_1_544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P) (ec53021_1634_1_129 P) → @Exists.{1} Real fun (v : Real) ↦ And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real v (OAI.NumberTheory.ABC.Transport.Expansion.level (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P) t)) (And (@LE.le.{0} Real Real.instLE (ec53021_1634_1_129 P) v) (@LE.le.{0} Real Real.instLE v (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (ec53021_1634_1_129 P)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.cross P (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P) (ec53021_1634_1_129 P) (ec53021_1634_1_542 P)

theorem ec53021_1634_1_545 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Exists.{1} Real fun (v : Real) ↦ And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real v (OAI.NumberTheory.ABC.Transport.Expansion.level (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P) t)) (And (@LE.le.{0} Real Real.instLE (ec53021_1634_1_129 P) v) (@LE.le.{0} Real Real.instLE v (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (ec53021_1634_1_129 P)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_1634_1_544 P (ec53021_1634_1_543 P)

theorem ec53021_1634_1_546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), (∀ (w : Real), And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real w (ec53021_1634_1_52 P (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P) t)) (And (@LE.le.{0} Real Real.instLE (ec53021_1634_1_129 P) w) (@LE.le.{0} Real Real.instLE w (ec53021_1634_1_222 P))) → Nonempty.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P)) → Nonempty.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Exists.casesOn.{1} Real (fun (v : Real) ↦ And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real v (ec53021_1634_1_52 P (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P) t)) (And (@LE.le.{0} Real Real.instLE (ec53021_1634_1_129 P) v) (@LE.le.{0} Real Real.instLE v (ec53021_1634_1_222 P)))) (fun (x : @Exists.{1} Real fun (v : Real) ↦ And (@Exists.{1} Nat fun (t : Nat) ↦ @Eq.{1} Real v (ec53021_1634_1_52 P (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.start P) t)) (And (@LE.le.{0} Real Real.instLE (ec53021_1634_1_129 P) v) (@LE.le.{0} Real Real.instLE v (ec53021_1634_1_222 P)))) ↦ Nonempty.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P)) (ec53021_1634_1_545 P)

theorem ec53021_1634_1_550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_211 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)

theorem ec53021_1634_1_551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)

theorem ec53021_1634_1_552 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_1634_1_211 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)

theorem ec53021_1634_1_554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)

theorem ec53021_1634_1_555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_553 P hub) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_1634_1_553 P hub)

theorem ec53021_1634_1_557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_1634_1_553 P hub)

theorem ec53021_1634_1_559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_553 P hub) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_553 P hub) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_1634_1_553 P hub)

theorem ec53021_1634_1_561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_553 P hub) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_1634_1_553 P hub)

theorem ec53021_1634_1_564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_1634_1_553 P hub)

theorem ec53021_1634_1_565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_210 (ec53021_1634_1_548 P hub) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_554 P hub ec53021_1634_1_210 (ec53021_1634_1_231 P) (ec53021_1634_1_548 P hub) (ec53021_1634_1_551 P hub)

theorem ec53021_1634_1_566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_205 (ec53021_1634_1_466 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_554 P hub ec53021_1634_1_205 (ec53021_1634_1_547 hub) (ec53021_1634_1_466 P) (ec53021_1634_1_565 P hub)

theorem ec53021_1634_1_567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_196 (ec53021_1634_1_465 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_554 P hub ec53021_1634_1_196 (ec53021_1634_1_60 P) (ec53021_1634_1_465 P) (ec53021_1634_1_566 P hub)

theorem ec53021_1634_1_568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_191 (ec53021_1634_1_463 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_554 P hub ec53021_1634_1_191 ec53021_1634_1_160 (ec53021_1634_1_463 P) (ec53021_1634_1_567 P hub)

theorem ec53021_1634_1_569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_188 (ec53021_1634_1_459 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_554 P hub ec53021_1634_1_188 (ec53021_1634_1_182 P) (ec53021_1634_1_459 P) (ec53021_1634_1_568 P hub)

theorem ec53021_1634_1_570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_177 (ec53021_1634_1_458 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_554 P hub ec53021_1634_1_177 (ec53021_1634_1_29 P) (ec53021_1634_1_458 P) (ec53021_1634_1_569 P hub)

theorem ec53021_1634_1_571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_169 (ec53021_1634_1_455 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_554 P hub ec53021_1634_1_169 (ec53021_1634_1_190 P) (ec53021_1634_1_455 P) (ec53021_1634_1_570 P hub)

theorem ec53021_1634_1_572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_161 (ec53021_1634_1_431 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_554 P hub ec53021_1634_1_161 (ec53021_1634_1_213 P) (ec53021_1634_1_431 P) (ec53021_1634_1_571 P hub)

theorem ec53021_1634_1_573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_149 (ec53021_1634_1_425 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_554 P hub ec53021_1634_1_149 (ec53021_1634_1_142 P) (ec53021_1634_1_425 P) (ec53021_1634_1_572 P hub)

theorem ec53021_1634_1_574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_145 (ec53021_1634_1_419 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_554 P hub ec53021_1634_1_145 (ec53021_1634_1_165 P) (ec53021_1634_1_419 P) (ec53021_1634_1_573 P hub)

theorem ec53021_1634_1_575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_133 (ec53021_1634_1_407 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_554 P hub ec53021_1634_1_133 (ec53021_1634_1_181 P) (ec53021_1634_1_407 P) (ec53021_1634_1_574 P hub)

theorem ec53021_1634_1_576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_124 (ec53021_1634_1_401 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_554 P hub ec53021_1634_1_124 (ec53021_1634_1_40 P) (ec53021_1634_1_401 P) (ec53021_1634_1_575 P hub)

theorem ec53021_1634_1_577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)) (ec53021_1634_1_40 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_211 ec53021_1634_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_550 P hub ec53021_1634_1_124 (ec53021_1634_1_40 P) (ec53021_1634_1_401 P) (ec53021_1634_1_575 P hub)

theorem ec53021_1634_1_578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_115 (ec53021_1634_1_380 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_554 P hub ec53021_1634_1_115 (ec53021_1634_1_138 P) (ec53021_1634_1_380 P) (ec53021_1634_1_576 P hub)

theorem ec53021_1634_1_579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_113 (ec53021_1634_1_362 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_554 P hub ec53021_1634_1_113 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec53021_1634_1_362 P) (ec53021_1634_1_578 P hub)

theorem ec53021_1634_1_580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_211 ec53021_1634_1_113) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_550 P hub ec53021_1634_1_113 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec53021_1634_1_362 P) (ec53021_1634_1_578 P hub)

theorem ec53021_1634_1_581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_107 ec53021_1634_1_335 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_554 P hub ec53021_1634_1_107 (ec53021_1634_1_130 P) ec53021_1634_1_335 (ec53021_1634_1_579 P hub)

theorem ec53021_1634_1_582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_99 ec53021_1634_1_305 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_554 P hub ec53021_1634_1_99 ec53021_1634_1_25 ec53021_1634_1_305 (ec53021_1634_1_581 P hub)

theorem ec53021_1634_1_583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_85 ec53021_1634_1_278 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_554 P hub ec53021_1634_1_85 ec53021_1634_1_30 ec53021_1634_1_278 (ec53021_1634_1_582 P hub)

theorem ec53021_1634_1_584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_1634_1_136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_1634_1_211 ec53021_1634_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_552 P hub ec53021_1634_1_65 ec53021_1634_1_136 ec53021_1634_1_178 (ec53021_1634_1_583 P hub)

theorem ec53021_1634_1_585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_65 ec53021_1634_1_178 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_554 P hub ec53021_1634_1_65 ec53021_1634_1_136 ec53021_1634_1_178 (ec53021_1634_1_583 P hub)

theorem ec53021_1634_1_587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_47 ec53021_1634_1_131 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_554 P hub ec53021_1634_1_47 ec53021_1634_1_20 ec53021_1634_1_131 (ec53021_1634_1_585 P hub)

theorem ec53021_1634_1_589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_7 ec53021_1634_1_84 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_554 P hub ec53021_1634_1_7 ec53021_1634_1_48 ec53021_1634_1_84 (ec53021_1634_1_587 P hub)

theorem ec53021_1634_1_592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_188 (ec53021_1634_1_459 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_569 P hub

theorem ec53021_1634_1_594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_553 P hub) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_553 P hub) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_559 P hub

theorem ec53021_1634_1_597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)) (ec53021_1634_1_40 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_211 ec53021_1634_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_577 P hub

theorem ec53021_1634_1_598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_169 (ec53021_1634_1_455 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_571 P hub

theorem ec53021_1634_1_599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_7 ec53021_1634_1_84 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_589 P hub

theorem ec53021_1634_1_603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_211 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_550 P hub

theorem ec53021_1634_1_604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_149 (ec53021_1634_1_425 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_573 P hub

theorem ec53021_1634_1_607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_161 (ec53021_1634_1_431 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_572 P hub

theorem ec53021_1634_1_608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_557 P hub

theorem ec53021_1634_1_610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_1634_1_136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_1634_1_211 ec53021_1634_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_584 P hub

theorem ec53021_1634_1_611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_124 (ec53021_1634_1_401 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_576 P hub

theorem ec53021_1634_1_612 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_553 P hub) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_561 P hub

theorem ec53021_1634_1_614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_196 (ec53021_1634_1_465 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_567 P hub

theorem ec53021_1634_1_615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_107 ec53021_1634_1_335 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_581 P hub

theorem ec53021_1634_1_616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_99 ec53021_1634_1_305 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_582 P hub

theorem ec53021_1634_1_618 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_211 ec53021_1634_1_113) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_580 P hub

theorem ec53021_1634_1_619 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_564 P hub

theorem ec53021_1634_1_621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_553 P hub) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_555 P hub

theorem ec53021_1634_1_622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_113 (ec53021_1634_1_362 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_579 P hub

theorem ec53021_1634_1_625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_553 P hub) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_612 P hub

theorem ec53021_1634_1_626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_619 P hub

theorem ec53021_1634_1_627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_161 (ec53021_1634_1_431 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_607 P hub

theorem ec53021_1634_1_629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 123692951913963068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 123692951913963068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 123692951913963068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_211 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_603 P hub

theorem ec53021_1634_1_630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_553 P hub) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_553 P hub) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_594 P hub

theorem ec53021_1634_1_631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_169 (ec53021_1634_1_455 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_598 P hub

theorem ec53021_1634_1_632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_196 (ec53021_1634_1_465 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_614 P hub

theorem ec53021_1634_1_633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_149 (ec53021_1634_1_425 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_604 P hub

theorem ec53021_1634_1_634 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_113 (ec53021_1634_1_362 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_622 P hub

theorem ec53021_1634_1_635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_188 (ec53021_1634_1_459 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_592 P hub

theorem ec53021_1634_1_636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_99 ec53021_1634_1_305 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_616 P hub

theorem ec53021_1634_1_637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_7 ec53021_1634_1_84 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_599 P hub

theorem ec53021_1634_1_638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)) (ec53021_1634_1_40 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_211 ec53021_1634_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_597 P hub

theorem ec53021_1634_1_639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_1634_1_136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_1634_1_211 ec53021_1634_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_610 P hub

theorem ec53021_1634_1_640 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_608 P hub

theorem ec53021_1634_1_641 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_1634_1_553 P hub) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_1634_1_553 P hub) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_621 P hub

theorem ec53021_1634_1_642 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub) ec53021_1634_1_124 (ec53021_1634_1_401 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_611 P hub

theorem ec53021_1634_1_643 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 123692951913963068) ec53021_1634_1_211 (ec53021_1634_1_549 P hub)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_1634_1_211 ec53021_1634_1_113) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (hub : Real) ↦ ec53021_1634_1_618 P hub

@[reducible] noncomputable def ec53021_2381_1_31 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_26

@[reducible] noncomputable def ec53021_2381_1_38 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_26

@[reducible] noncomputable def ec53021_2381_1_45 :
    Nat :=
  ec53021_2381_1_38 (nat_lit 1)

@[reducible] noncomputable def ec53021_2381_1_46 :
    Nat :=
  ec53021_2381_1_31 (nat_lit 1)

theorem ec53021_2381_1_51 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2381_1_18 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2381_1_18 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2381_1_18 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2381_1_18 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2381_1_18 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2381_1_18 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2381_1_18 P) → @LE.le.{0} Real Real.instLE (ec53021_2381_1_18 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2381_1_18 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec53021_2381_1_18 P)

@[reducible] noncomputable def ec53021_2381_1_56 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec53021_2381_1_45

@[reducible] noncomputable def ec53021_2381_1_58 :
    Nat :=
  ec53021_2381_1_31 ec53021_2381_1_3

@[reducible] noncomputable def ec53021_2381_1_61 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_2381_1_46

@[reducible] noncomputable def ec53021_2381_1_76 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec53021_2381_1_61

theorem ec53021_2381_1_90 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2381_1_18 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2381_1_18 P) ec53021_2381_1_29)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2381_1_18 P) ec53021_2381_1_29)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_2381_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2381_1_18 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_2381_1_18 P) → @LE.le.{0} Real Real.instLE (ec53021_2381_1_18 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_2381_1_18 P) ec53021_2381_1_29) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_2381_1_51 P ec53021_2381_1_29 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec53021_2381_1_94 :
    Nat :=
  Nat.add ec53021_2381_1_56 ec53021_2381_1_58

@[reducible] noncomputable def ec53021_2381_1_146 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_144

@[reducible] noncomputable def ec53021_2381_1_148 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_144

@[reducible] noncomputable def ec53021_2381_1_151 :
    Nat :=
  ec53021_2381_1_146 (nat_lit 1)

@[reducible] noncomputable def ec53021_2381_1_152 :
    Nat :=
  ec53021_2381_1_148 (nat_lit 1)

@[reducible] noncomputable def ec53021_2381_1_155 :
    Nat :=
  ec53021_2381_1_148 ec53021_2381_1_6

@[reducible] noncomputable def ec53021_2381_1_158 :
    Nat :=
  ec53021_2381_1_146 ec53021_2381_1_6

@[reducible] noncomputable def ec53021_2381_1_162 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_2381_1_158

@[reducible] noncomputable def ec53021_2381_1_164 :
    Nat :=
  ec53021_2381_1_148 ec53021_2381_1_24

@[reducible] noncomputable def ec53021_2381_1_165 :
    Nat :=
  ec53021_2381_1_146 ec53021_2381_1_24

@[reducible] noncomputable def ec53021_2381_1_167 :
    Nat :=
  ec53021_2381_1_148 ec53021_2381_1_52

@[reducible] noncomputable def ec53021_2381_1_168 :
    Nat :=
  ec53021_2381_1_146 ec53021_2381_1_52

@[reducible] noncomputable def ec53021_2381_1_171 :
    Nat :=
  Nat.mul (nat_lit 594) ec53021_2381_1_164

@[reducible] noncomputable def ec53021_2381_1_173 :
    Nat :=
  ec53021_2381_1_1 ec53021_2381_1_162

@[reducible] noncomputable def ec53021_2381_1_175 :
    Nat :=
  ec53021_2381_1_148 ec53021_2381_1_64

@[reducible] noncomputable def ec53021_2381_1_176 :
    Nat :=
  ec53021_2381_1_146 ec53021_2381_1_64

@[reducible] noncomputable def ec53021_2381_1_184 :
    Nat :=
  ec53021_2381_1_146 ec53021_2381_1_70

@[reducible] noncomputable def ec53021_2381_1_187 :
    Nat :=
  ec53021_2381_1_148 ec53021_2381_1_70

@[reducible] noncomputable def ec53021_2381_1_192 :
    Nat :=
  ec53021_2381_1_146 ec53021_2381_1_82

@[reducible] noncomputable def ec53021_2381_1_193 :
    Nat :=
  ec53021_2381_1_148 ec53021_2381_1_82

@[reducible] noncomputable def ec53021_2381_1_196 :
    Nat :=
  ec53021_2381_1_146 ec53021_2381_1_88

@[reducible] noncomputable def ec53021_2381_1_197 :
    Nat :=
  Nat.mul (nat_lit 196) ec53021_2381_1_192

@[reducible] noncomputable def ec53021_2381_1_200 :
    Nat :=
  ec53021_2381_1_148 ec53021_2381_1_88

@[reducible] noncomputable def ec53021_2381_1_202 :
    Nat :=
  Nat.mul (nat_lit 200) ec53021_2381_1_193

@[reducible] noncomputable def ec53021_2381_1_205 :
    Nat :=
  ec53021_2381_1_148 ec53021_2381_1_93

@[reducible] noncomputable def ec53021_2381_1_207 :
    Nat :=
  ec53021_2381_1_146 ec53021_2381_1_93

@[reducible] noncomputable def ec53021_2381_1_209 :
    Nat :=
  ec53021_2381_1_146 ec53021_2381_1_95

@[reducible] noncomputable def ec53021_2381_1_212 :
    Nat :=
  ec53021_2381_1_148 ec53021_2381_1_95

@[reducible] noncomputable def ec53021_2381_1_213 :
    Nat :=
  ec53021_2381_1_146 ec53021_2381_1_105

theorem ec53021_2381_1_214 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_2381_1_26 ec53021_2381_1_194 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec53021_2381_1_26 ec53021_2381_1_194) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec53021_2381_1_26 ec53021_2381_1_194

theorem ec53021_2381_1_218 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_2381_1_26 ec53021_2381_1_194 ec53021_2381_1_26 ec53021_2381_1_194 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec53021_2381_1_26 ec53021_2381_1_194

theorem ec53021_2381_1_219 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_2381_1_26 ec53021_2381_1_194 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec53021_2381_1_26 ec53021_2381_1_194) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec53021_2381_1_26 ec53021_2381_1_194

@[reducible] noncomputable def ec53021_2381_1_221 :
    Nat :=
  ec53021_2381_1_148 ec53021_2381_1_105

@[reducible] noncomputable def ec53021_2381_1_222 :
    Nat :=
  ec53021_2381_1_148 ec53021_2381_1_114

@[reducible] noncomputable def ec53021_2381_1_223 :
    Nat :=
  ec53021_2381_1_146 ec53021_2381_1_114

@[reducible] noncomputable def ec53021_2381_1_224 :
    Nat :=
  ec53021_2381_1_148 ec53021_2381_1_117

@[reducible] noncomputable def ec53021_2381_1_225 :
    Nat :=
  ec53021_2381_1_146 ec53021_2381_1_117

@[reducible] noncomputable def ec53021_2381_1_226 :
    Nat :=
  ec53021_2381_1_148 ec53021_2381_1_122

@[reducible] noncomputable def ec53021_2381_1_227 :
    Nat :=
  ec53021_2381_1_146 ec53021_2381_1_122

@[reducible] noncomputable def ec53021_2381_1_229 :
    Nat :=
  ec53021_2381_1_146 ec53021_2381_1_124

@[reducible] noncomputable def ec53021_2381_1_230 :
    Nat :=
  ec53021_2381_1_148 ec53021_2381_1_124

@[reducible] noncomputable def ec53021_2381_1_233 :
    Nat :=
  Nat.mul (nat_lit 3) ec53021_2381_1_229

@[reducible] noncomputable def ec53021_2381_1_234 :
    Nat :=
  ec53021_2381_1_146 ec53021_2381_1_128

@[reducible] noncomputable def ec53021_2381_1_235 :
    Nat :=
  ec53021_2381_1_148 ec53021_2381_1_128

@[reducible] noncomputable def ec53021_2381_1_237 :
    Nat :=
  ec53021_2381_1_148 ec53021_2381_1_132

@[reducible] noncomputable def ec53021_2381_1_238 :
    Nat :=
  Nat.mul (nat_lit 2) ec53021_2381_1_234

@[reducible] noncomputable def ec53021_2381_1_239 :
    Nat :=
  Nat.mul (nat_lit 3) ec53021_2381_1_234

@[reducible] noncomputable def ec53021_2381_1_240 :
    Nat :=
  ec53021_2381_1_146 ec53021_2381_1_132

@[reducible] noncomputable def ec53021_2381_1_241 :
    Nat :=
  Nat.mul (nat_lit 10) ec53021_2381_1_235

@[reducible] noncomputable def ec53021_2381_1_242 :
    Nat :=
  ec53021_2381_1_146 ec53021_2381_1_136

@[reducible] noncomputable def ec53021_2381_1_243 :
    Nat :=
  ec53021_2381_1_148 ec53021_2381_1_136

@[reducible] noncomputable def ec53021_2381_1_244 :
    Nat :=
  Nat.mul (nat_lit 3) ec53021_2381_1_242

@[reducible] noncomputable def ec53021_2381_1_245 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_2381_1_242

@[reducible] noncomputable def ec53021_2381_1_247 :
    Nat :=
  Nat.mul (nat_lit 10) ec53021_2381_1_243

@[reducible] noncomputable def ec53021_2381_1_261 :
    Nat :=
  Nat.add ec53021_2381_1_167 ec53021_2381_1_151

@[reducible] noncomputable def ec53021_2381_1_262 :
    Nat :=
  Nat.add ec53021_2381_1_155 ec53021_2381_1_165

@[reducible] noncomputable def ec53021_2381_1_266 :
    Nat :=
  ec53021_2381_1_1 ec53021_2381_1_262

@[reducible] noncomputable def ec53021_2381_1_267 :
    Nat :=
  ec53021_2381_1_9 ec53021_2381_1_261

@[reducible] noncomputable def ec53021_2381_1_271 :
    Nat :=
  Nat.add ec53021_2381_1_152 ec53021_2381_1_192

@[reducible] noncomputable def ec53021_2381_1_274 :
    Nat :=
  ec53021_2381_1_9 ec53021_2381_1_271

@[reducible] noncomputable def ec53021_2381_1_279 :
    Nat :=
  Nat.add ec53021_2381_1_202 ec53021_2381_1_184

@[reducible] noncomputable def ec53021_2381_1_280 :
    Nat :=
  Nat.add ec53021_2381_1_187 ec53021_2381_1_196

@[reducible] noncomputable def ec53021_2381_1_283 :
    Nat :=
  ec53021_2381_1_9 ec53021_2381_1_280

@[reducible] noncomputable def ec53021_2381_1_284 :
    Nat :=
  ec53021_2381_1_9 ec53021_2381_1_279

@[reducible] noncomputable def ec53021_2381_1_288 :
    Nat :=
  Nat.add ec53021_2381_1_207 ec53021_2381_1_209

@[reducible] noncomputable def ec53021_2381_1_289 :
    Nat :=
  Nat.add ec53021_2381_1_164 ec53021_2381_1_234

@[reducible] noncomputable def ec53021_2381_1_292 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1279)) ec53021_2381_1_289

@[reducible] noncomputable def ec53021_2381_1_294 :
    Nat :=
  Nat.add ec53021_2381_1_224 ec53021_2381_1_197

@[reducible] noncomputable def ec53021_2381_1_297 :
    Nat :=
  Nat.add ec53021_2381_1_230 ec53021_2381_1_192

@[reducible] noncomputable def ec53021_2381_1_298 :
    Nat :=
  Nat.add ec53021_2381_1_241 ec53021_2381_1_175

@[reducible] noncomputable def ec53021_2381_1_299 :
    Nat :=
  ec53021_2381_1_9 ec53021_2381_1_294

@[reducible] noncomputable def ec53021_2381_1_300 :
    Nat :=
  Nat.add ec53021_2381_1_171 ec53021_2381_1_245

@[reducible] noncomputable def ec53021_2381_1_301 :
    Nat :=
  Nat.add ec53021_2381_1_213 ec53021_2381_1_223

@[reducible] noncomputable def ec53021_2381_1_302 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 767)) ec53021_2381_1_297

@[reducible] noncomputable def ec53021_2381_1_303 :
    Nat :=
  Nat.add ec53021_2381_1_247 ec53021_2381_1_176

@[reducible] noncomputable def ec53021_2381_1_304 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6)) ec53021_2381_1_300

@[reducible] noncomputable def ec53021_2381_1_305 :
    Nat :=
  ec53021_2381_1_9 ec53021_2381_1_303

@[reducible] noncomputable def ec53021_2381_1_306 :
    Nat :=
  Nat.add ec53021_2381_1_225 ec53021_2381_1_227

@[reducible] noncomputable def ec53021_2381_1_307 :
    Nat :=
  Nat.add ec53021_2381_1_221 ec53021_2381_1_233

@[reducible] noncomputable def ec53021_2381_1_308 :
    Nat :=
  ec53021_2381_1_9 ec53021_2381_1_307

@[reducible] noncomputable def ec53021_2381_1_309 :
    Nat :=
  Nat.add ec53021_2381_1_222 ec53021_2381_1_238

@[reducible] noncomputable def ec53021_2381_1_313 :
    Nat :=
  ec53021_2381_1_9 ec53021_2381_1_309

@[reducible] noncomputable def ec53021_2381_1_315 :
    Nat :=
  Nat.add ec53021_2381_1_239 ec53021_2381_1_240

@[reducible] noncomputable def ec53021_2381_1_317 :
    Nat :=
  Nat.add ec53021_2381_1_237 ec53021_2381_1_244

@[reducible] noncomputable def ec53021_2381_1_318 :
    Nat :=
  ec53021_2381_1_9 ec53021_2381_1_317

@[reducible] noncomputable def ec53021_2381_1_324 :
    Nat :=
  Nat.add ec53021_2381_1_298 ec53021_2381_1_168

@[reducible] noncomputable def ec53021_2381_1_326 :
    Nat :=
  Nat.add ec53021_2381_1_200 ec53021_2381_1_288

theorem ec53021_2381_1_327 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec53021_2381_1_26 ec53021_2381_1_194 ec53021_2381_1_3 ec53021_2381_1_66 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec53021_2381_1_26 ec53021_2381_1_194 ec53021_2381_1_3 ec53021_2381_1_140 ec53021_2381_1_66 ec53021_2381_1_218

@[reducible] noncomputable def ec53021_2381_1_328 :
    Nat :=
  ec53021_2381_1_9 ec53021_2381_1_324

@[reducible] noncomputable def ec53021_2381_1_329 :
    Nat :=
  Nat.add ec53021_2381_1_302 ec53021_2381_1_173

@[reducible] noncomputable def ec53021_2381_1_330 :
    Nat :=
  ec53021_2381_1_9 ec53021_2381_1_326

@[reducible] noncomputable def ec53021_2381_1_331 :
    Nat :=
  Nat.add ec53021_2381_1_205 ec53021_2381_1_301

@[reducible] noncomputable def ec53021_2381_1_332 :
    Nat :=
  ec53021_2381_1_9 ec53021_2381_1_331

@[reducible] noncomputable def ec53021_2381_1_333 :
    Nat :=
  Nat.add ec53021_2381_1_212 ec53021_2381_1_306

@[reducible] noncomputable def ec53021_2381_1_337 :
    Nat :=
  ec53021_2381_1_9 ec53021_2381_1_333

@[reducible] noncomputable def ec53021_2381_1_338 :
    Nat :=
  Nat.add ec53021_2381_1_266 ec53021_2381_1_284

@[reducible] noncomputable def ec53021_2381_1_339 :
    Nat :=
  Nat.add ec53021_2381_1_226 ec53021_2381_1_315

@[reducible] noncomputable def ec53021_2381_1_340 :
    Nat :=
  ec53021_2381_1_9 ec53021_2381_1_339

@[reducible] noncomputable def ec53021_2381_1_347 :
    Nat :=
  Nat.add ec53021_2381_1_308 ec53021_2381_1_299

@[reducible] noncomputable def ec53021_2381_1_348 :
    Nat :=
  Nat.add ec53021_2381_1_274 ec53021_2381_1_330

@[reducible] noncomputable def ec53021_2381_1_349 :
    Nat :=
  Nat.add ec53021_2381_1_318 ec53021_2381_1_304

@[reducible] noncomputable def ec53021_2381_1_352 :
    Nat :=
  Nat.add ec53021_2381_1_328 ec53021_2381_1_305

@[reducible] noncomputable def ec53021_2381_1_355 :
    Nat :=
  Nat.add ec53021_2381_1_340 ec53021_2381_1_292

@[reducible] noncomputable def ec53021_2381_1_358 :
    Nat :=
  Nat.add ec53021_2381_1_329 ec53021_2381_1_338

@[reducible] noncomputable def ec53021_2381_1_359 :
    Nat :=
  Nat.add ec53021_2381_1_332 ec53021_2381_1_337

@[reducible] noncomputable def ec53021_2381_1_360 :
    Nat :=
  Nat.add ec53021_2381_1_267 ec53021_2381_1_352

theorem ec53021_2381_1_367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P) ec53021_2381_1_123 (ec53021_2381_1_364 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P)

theorem ec53021_2381_1_370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17814448) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17814448) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17814448) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P)

theorem ec53021_2381_1_372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_366 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_366 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_2381_1_366 P)

theorem ec53021_2381_1_373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_366 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_366 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_2381_1_366 P)

theorem ec53021_2381_1_374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_366 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_366 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_366 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_2381_1_366 P)

theorem ec53021_2381_1_375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_366 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_366 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_2381_1_366 P)

theorem ec53021_2381_1_377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_366 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_366 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_2381_1_366 P)

theorem ec53021_2381_1_378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_366 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_366 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_366 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_2381_1_366 P)

@[reducible] noncomputable def ec53021_2381_1_379 :
    Nat :=
  Nat.add ec53021_2381_1_313 ec53021_2381_1_355

@[reducible] noncomputable def ec53021_2381_1_381 :
    Nat :=
  Nat.add ec53021_2381_1_283 ec53021_2381_1_359

@[reducible] noncomputable def ec53021_2381_1_391 :
    Nat :=
  Nat.add ec53021_2381_1_349 ec53021_2381_1_360

@[reducible] noncomputable def ec53021_2381_1_393 :
    Nat :=
  Nat.add ec53021_2381_1_347 ec53021_2381_1_379

@[reducible] noncomputable def ec53021_2381_1_395 :
    Nat :=
  Nat.add ec53021_2381_1_348 ec53021_2381_1_381

theorem ec53021_2381_1_396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284144) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284144) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_144 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)

theorem ec53021_2381_1_397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) ec53021_2381_1_144 (ec53021_2381_1_394 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)

theorem ec53021_2381_1_399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284144) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284144) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)

theorem ec53021_2381_1_400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284144) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284144) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284144) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_144 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)

theorem ec53021_2381_1_401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_2381_1_398 P)

theorem ec53021_2381_1_402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_2381_1_398 P)

theorem ec53021_2381_1_403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_2381_1_398 P)

theorem ec53021_2381_1_404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_2381_1_398 P)

theorem ec53021_2381_1_405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_2381_1_398 P)

theorem ec53021_2381_1_406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_2381_1_398 P)

theorem ec53021_2381_1_407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_2381_1_398 P)

theorem ec53021_2381_1_408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_2381_1_398 P)

theorem ec53021_2381_1_409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_2381_1_398 P)

theorem ec53021_2381_1_410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) ec53021_2381_1_14 ec53021_2381_1_234 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53021_2381_1_14) (Nat.mul n ec53021_2381_1_234) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_403 P ec53021_2381_1_14 ec53021_2381_1_234

theorem ec53021_2381_1_411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) ec53021_2381_1_11 ec53021_2381_1_242 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53021_2381_1_11) (Nat.mul n ec53021_2381_1_242) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_403 P ec53021_2381_1_11 ec53021_2381_1_242

@[reducible] noncomputable def ec53021_2381_1_413 :
    Nat :=
  Nat.add ec53021_2381_1_358 ec53021_2381_1_393

theorem ec53021_2381_1_415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P) ec53021_2381_1_120 (ec53021_2381_1_361 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_370 P ec53021_2381_1_120 ec53021_2381_1_11 (ec53021_2381_1_361 P) (ec53021_2381_1_367 P)

@[reducible] noncomputable def ec53021_2381_1_420 :
    Nat :=
  Nat.add ec53021_2381_1_391 ec53021_2381_1_395

theorem ec53021_2381_1_422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53021_2381_1_140) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53021_2381_1_0 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec53021_2381_1_140 (ec53021_2381_1_0 P) (OAI.NumberTheory.ABC.Scale.hS (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec53021_2381_1_26 ec53021_2381_1_194 (Nat.add ec53021_2381_1_76 ec53021_2381_1_94) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2381_1_140 (nat_lit 0) (ec53021_2381_1_38 ec53021_2381_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53021_2381_1_215) (ec53021_2381_1_214 ec53021_2381_1_3 ec53021_2381_1_140 ec53021_2381_1_66 ec53021_2381_1_218) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_2381_1_215 ec53021_2381_1_76 ec53021_2381_1_94 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_2381_1_215 ec53021_2381_1_61 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_2381_1_215 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2381_1_32 (nat_lit 0) ec53021_2381_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53021_2381_1_215) (ec53021_2381_1_219 (nat_lit 1) ec53021_2381_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec53021_2381_1_327) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_2381_1_215 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec53021_2381_1_32) ec53021_2381_1_140 ec53021_2381_1_56 ec53021_2381_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_2381_1_215 ec53021_2381_1_32 ec53021_2381_1_45 (nat_lit 10000000000) (ec53021_2381_1_214 (nat_lit 1) ec53021_2381_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec53021_2381_1_327)) (ec53021_2381_1_219 ec53021_2381_1_3 ec53021_2381_1_140 ec53021_2381_1_66 ec53021_2381_1_218) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53021_2381_1_140 ec53021_2381_1_32 Bool.false (nat_lit 10000000000) (nat_lit 0) ec53021_2381_1_125))))

theorem ec53021_2381_1_423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P) ec53021_2381_1_119 (ec53021_2381_1_357 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_370 P ec53021_2381_1_119 ec53021_2381_1_16 (ec53021_2381_1_357 P) (ec53021_2381_1_415 P)

theorem ec53021_2381_1_424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) ec53021_2381_1_136 (ec53021_2381_1_392 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_399 P ec53021_2381_1_136 ec53021_2381_1_11 (ec53021_2381_1_392 P) (ec53021_2381_1_397 P)

theorem ec53021_2381_1_425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) ec53021_2381_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_144 ec53021_2381_1_136) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_396 P ec53021_2381_1_136 ec53021_2381_1_11 (ec53021_2381_1_392 P) (ec53021_2381_1_397 P)

theorem ec53021_2381_1_426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P) ec53021_2381_1_112 (ec53021_2381_1_354 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_370 P ec53021_2381_1_112 ec53021_2381_1_13 (ec53021_2381_1_354 P) (ec53021_2381_1_423 P)

theorem ec53021_2381_1_427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P) ec53021_2381_1_106 (ec53021_2381_1_353 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_370 P ec53021_2381_1_106 ec53021_2381_1_14 (ec53021_2381_1_353 P) (ec53021_2381_1_426 P)

theorem ec53021_2381_1_429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) ec53021_2381_1_132 (ec53021_2381_1_390 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_399 P ec53021_2381_1_132 ec53021_2381_1_16 (ec53021_2381_1_390 P) (ec53021_2381_1_424 P)

theorem ec53021_2381_1_430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P) ec53021_2381_1_99 (ec53021_2381_1_350 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_370 P ec53021_2381_1_99 ec53021_2381_1_12 (ec53021_2381_1_350 P) (ec53021_2381_1_427 P)

theorem ec53021_2381_1_431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) ec53021_2381_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_144 ec53021_2381_1_128) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_396 P ec53021_2381_1_128 ec53021_2381_1_14 (ec53021_2381_1_389 P) (ec53021_2381_1_429 P)

theorem ec53021_2381_1_432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) ec53021_2381_1_128 (ec53021_2381_1_389 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_399 P ec53021_2381_1_128 ec53021_2381_1_14 (ec53021_2381_1_389 P) (ec53021_2381_1_429 P)

theorem ec53021_2381_1_433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P) ec53021_2381_1_91 (ec53021_2381_1_346 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_370 P ec53021_2381_1_91 ec53021_2381_1_17 (ec53021_2381_1_346 P) (ec53021_2381_1_430 P)

theorem ec53021_2381_1_434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P) ec53021_2381_1_87 (ec53021_2381_1_335 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_370 P ec53021_2381_1_87 (ec53021_2381_1_181 P) (ec53021_2381_1_335 P) (ec53021_2381_1_433 P)

theorem ec53021_2381_1_435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P) ec53021_2381_1_81 (ec53021_2381_1_310 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_370 P ec53021_2381_1_81 ec53021_2381_1_147 (ec53021_2381_1_310 P) (ec53021_2381_1_434 P)

theorem ec53021_2381_1_436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) ec53021_2381_1_124 (ec53021_2381_1_387 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_399 P ec53021_2381_1_124 (ec53021_2381_1_49 P) (ec53021_2381_1_387 P) (ec53021_2381_1_432 P)

theorem ec53021_2381_1_437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P) ec53021_2381_1_73 (ec53021_2381_1_295 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_370 P ec53021_2381_1_73 (ec53021_2381_1_23 P) (ec53021_2381_1_295 P) (ec53021_2381_1_435 P)

theorem ec53021_2381_1_439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P) ec53021_2381_1_65 (ec53021_2381_1_259 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_370 P ec53021_2381_1_65 (ec53021_2381_1_109 P) (ec53021_2381_1_259 P) (ec53021_2381_1_437 P)

theorem ec53021_2381_1_440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) ec53021_2381_1_122 (ec53021_2381_1_386 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_399 P ec53021_2381_1_122 ec53021_2381_1_12 (ec53021_2381_1_386 P) (ec53021_2381_1_436 P)

theorem ec53021_2381_1_441 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P) ec53021_2381_1_53 (ec53021_2381_1_232 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_370 P ec53021_2381_1_53 (ec53021_2381_1_49 P) (ec53021_2381_1_232 P) (ec53021_2381_1_439 P)

theorem ec53021_2381_1_442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P) ec53021_2381_1_28 ec53021_2381_1_143 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_370 P ec53021_2381_1_28 (ec53021_2381_1_116 P) ec53021_2381_1_143 (ec53021_2381_1_441 P)

theorem ec53021_2381_1_443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) ec53021_2381_1_117 (ec53021_2381_1_383 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_399 P ec53021_2381_1_117 (ec53021_2381_1_109 P) (ec53021_2381_1_383 P) (ec53021_2381_1_440 P)

theorem ec53021_2381_1_445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17814448) ec53021_2381_1_123 (ec53021_2381_1_364 P) ec53021_2381_1_2 ec53021_2381_1_67 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_370 P ec53021_2381_1_2 ec53021_2381_1_104 ec53021_2381_1_67 (ec53021_2381_1_442 P)

theorem ec53021_2381_1_446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (ec53021_2381_1_48 P) ec53021_2381_1_197 → @Eq.{1} Real (ec53021_2381_1_109 P) (ec53021_2381_1_48 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_224 ec53021_2381_1_197) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_406 P (ec53021_2381_1_109 P) (ec53021_2381_1_48 P) ec53021_2381_1_224 ec53021_2381_1_197 (ec53021_2381_1_400 P ec53021_2381_1_117 (ec53021_2381_1_109 P) (ec53021_2381_1_383 P) (ec53021_2381_1_440 P))

theorem ec53021_2381_1_447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) ec53021_2381_1_12 ec53021_2381_1_227 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2381_1_109 P) ec53021_2381_1_12) (Nat.add ec53021_2381_1_225 ec53021_2381_1_227) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_405 P (ec53021_2381_1_109 P) ec53021_2381_1_12 ec53021_2381_1_225 ec53021_2381_1_227 (ec53021_2381_1_396 P ec53021_2381_1_117 (ec53021_2381_1_109 P) (ec53021_2381_1_383 P) (ec53021_2381_1_440 P))

theorem ec53021_2381_1_450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2381_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_144 ec53021_2381_1_114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_400 P ec53021_2381_1_114 ec53021_2381_1_15 (ec53021_2381_1_380 P) (ec53021_2381_1_443 P)

theorem ec53021_2381_1_451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) ec53021_2381_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_144 ec53021_2381_1_114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_396 P ec53021_2381_1_114 ec53021_2381_1_15 (ec53021_2381_1_380 P) (ec53021_2381_1_443 P)

theorem ec53021_2381_1_452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) ec53021_2381_1_114 (ec53021_2381_1_380 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_399 P ec53021_2381_1_114 ec53021_2381_1_15 (ec53021_2381_1_380 P) (ec53021_2381_1_443 P)

theorem ec53021_2381_1_455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2381_1_33 ec53021_2381_1_16) (Nat.add ec53021_2381_1_239 ec53021_2381_1_240) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_405 P ec53021_2381_1_33 ec53021_2381_1_16 ec53021_2381_1_239 ec53021_2381_1_240 (ec53021_2381_1_410 P (nat_lit 3) (ec53021_2381_1_431 P)) (ec53021_2381_1_396 P ec53021_2381_1_132 ec53021_2381_1_16 (ec53021_2381_1_390 P) (ec53021_2381_1_424 P))

theorem ec53021_2381_1_457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53021_2381_1_14) ec53021_2381_1_238 → @Eq.{1} Real ec53021_2381_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53021_2381_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_222 ec53021_2381_1_238) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_406 P ec53021_2381_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53021_2381_1_14) ec53021_2381_1_222 ec53021_2381_1_238 (ec53021_2381_1_450 P)

theorem ec53021_2381_1_459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2381_1_115 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_144 ec53021_2381_1_105) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_400 P ec53021_2381_1_105 (ec53021_2381_1_115 P) (ec53021_2381_1_365 P) (ec53021_2381_1_452 P)

theorem ec53021_2381_1_460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) ec53021_2381_1_105 (ec53021_2381_1_365 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_399 P ec53021_2381_1_105 (ec53021_2381_1_115 P) (ec53021_2381_1_365 P) (ec53021_2381_1_452 P)

theorem ec53021_2381_1_461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) (ec53021_2381_1_115 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_144 ec53021_2381_1_105) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_396 P ec53021_2381_1_105 (ec53021_2381_1_115 P) (ec53021_2381_1_365 P) (ec53021_2381_1_452 P)

theorem ec53021_2381_1_469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) ec53021_2381_1_15 ec53021_2381_1_223 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2381_1_115 P) ec53021_2381_1_15) (Nat.add ec53021_2381_1_213 ec53021_2381_1_223) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_405 P (ec53021_2381_1_115 P) ec53021_2381_1_15 ec53021_2381_1_213 ec53021_2381_1_223 (ec53021_2381_1_461 P)

theorem ec53021_2381_1_470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec53021_2381_1_49 P)) ec53021_2381_1_233 → @Eq.{1} Real (ec53021_2381_1_115 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec53021_2381_1_49 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_221 ec53021_2381_1_233) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_406 P (ec53021_2381_1_115 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec53021_2381_1_49 P)) ec53021_2381_1_221 ec53021_2381_1_233 (ec53021_2381_1_459 P)

theorem ec53021_2381_1_474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) (ec53021_2381_1_181 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_144 ec53021_2381_1_95) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_396 P ec53021_2381_1_95 (ec53021_2381_1_181 P) (ec53021_2381_1_356 P) (ec53021_2381_1_460 P)

theorem ec53021_2381_1_475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2381_1_181 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_144 ec53021_2381_1_95) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_400 P ec53021_2381_1_95 (ec53021_2381_1_181 P) (ec53021_2381_1_356 P) (ec53021_2381_1_460 P)

theorem ec53021_2381_1_476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) ec53021_2381_1_95 (ec53021_2381_1_356 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_399 P ec53021_2381_1_95 (ec53021_2381_1_181 P) (ec53021_2381_1_356 P) (ec53021_2381_1_460 P)

theorem ec53021_2381_1_486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (ec53021_2381_1_121 P) ec53021_2381_1_306 → @Eq.{1} Real (ec53021_2381_1_181 P) (ec53021_2381_1_121 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_212 ec53021_2381_1_306) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_406 P (ec53021_2381_1_181 P) (ec53021_2381_1_121 P) ec53021_2381_1_212 ec53021_2381_1_306 (ec53021_2381_1_475 P)

theorem ec53021_2381_1_487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2381_1_188 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_144 ec53021_2381_1_93) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_400 P ec53021_2381_1_93 (ec53021_2381_1_188 P) (ec53021_2381_1_351 P) (ec53021_2381_1_476 P)

theorem ec53021_2381_1_488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) ec53021_2381_1_93 (ec53021_2381_1_351 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_399 P ec53021_2381_1_93 (ec53021_2381_1_188 P) (ec53021_2381_1_351 P) (ec53021_2381_1_476 P)

theorem ec53021_2381_1_489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) (ec53021_2381_1_188 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_144 ec53021_2381_1_93) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_396 P ec53021_2381_1_93 (ec53021_2381_1_188 P) (ec53021_2381_1_351 P) (ec53021_2381_1_476 P)

theorem ec53021_2381_1_493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (ec53021_2381_1_181 P) ec53021_2381_1_209 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2381_1_188 P) (ec53021_2381_1_181 P)) (Nat.add ec53021_2381_1_207 ec53021_2381_1_209) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_405 P (ec53021_2381_1_188 P) (ec53021_2381_1_181 P) ec53021_2381_1_207 ec53021_2381_1_209 (ec53021_2381_1_489 P)

theorem ec53021_2381_1_494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2381_1_115 P) ec53021_2381_1_15) ec53021_2381_1_301 → @Eq.{1} Real (ec53021_2381_1_188 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2381_1_115 P) ec53021_2381_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_205 ec53021_2381_1_301) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_406 P (ec53021_2381_1_188 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2381_1_115 P) ec53021_2381_1_15) ec53021_2381_1_205 ec53021_2381_1_301 (ec53021_2381_1_487 P)

theorem ec53021_2381_1_495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) (ec53021_2381_1_281 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_144 ec53021_2381_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_396 P ec53021_2381_1_88 (ec53021_2381_1_281 P) (ec53021_2381_1_325 P) (ec53021_2381_1_488 P)

theorem ec53021_2381_1_496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) ec53021_2381_1_88 (ec53021_2381_1_325 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_399 P ec53021_2381_1_88 (ec53021_2381_1_281 P) (ec53021_2381_1_325 P) (ec53021_2381_1_488 P)

theorem ec53021_2381_1_497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2381_1_281 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_144 ec53021_2381_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_400 P ec53021_2381_1_88 (ec53021_2381_1_281 P) (ec53021_2381_1_325 P) (ec53021_2381_1_488 P)

theorem ec53021_2381_1_503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2381_1_23 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_144 ec53021_2381_1_82) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_400 P ec53021_2381_1_82 (ec53021_2381_1_23 P) (ec53021_2381_1_316 P) (ec53021_2381_1_496 P)

theorem ec53021_2381_1_504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) (ec53021_2381_1_23 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_144 ec53021_2381_1_82) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_396 P ec53021_2381_1_82 (ec53021_2381_1_23 P) (ec53021_2381_1_316 P) (ec53021_2381_1_496 P)

theorem ec53021_2381_1_505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) ec53021_2381_1_82 (ec53021_2381_1_316 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_399 P ec53021_2381_1_82 (ec53021_2381_1_23 P) (ec53021_2381_1_316 P) (ec53021_2381_1_496 P)

theorem ec53021_2381_1_506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2381_1_188 P) (ec53021_2381_1_181 P)) ec53021_2381_1_288 → @Eq.{1} Real (ec53021_2381_1_281 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2381_1_188 P) (ec53021_2381_1_181 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_200 ec53021_2381_1_288) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_406 P (ec53021_2381_1_281 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2381_1_188 P) (ec53021_2381_1_181 P)) ec53021_2381_1_200 ec53021_2381_1_288 (ec53021_2381_1_497 P)

theorem ec53021_2381_1_509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec53021_2381_1_23 P))) (Nat.mul (nat_lit 200) ec53021_2381_1_193) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_409 P (ec53021_2381_1_23 P) ec53021_2381_1_193 (nat_lit 200) (ec53021_2381_1_503 P)

theorem ec53021_2381_1_510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 196) (ec53021_2381_1_23 P)) (Nat.mul (nat_lit 196) ec53021_2381_1_192) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_403 P (ec53021_2381_1_23 P) ec53021_2381_1_192 (nat_lit 196) (ec53021_2381_1_504 P)

theorem ec53021_2381_1_511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) (ec53021_2381_1_111 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_144 ec53021_2381_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_396 P ec53021_2381_1_70 (ec53021_2381_1_111 P) ec53021_2381_1_287 (ec53021_2381_1_505 P)

theorem ec53021_2381_1_512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) ec53021_2381_1_70 ec53021_2381_1_287 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_399 P ec53021_2381_1_70 (ec53021_2381_1_111 P) ec53021_2381_1_287 (ec53021_2381_1_505 P)

theorem ec53021_2381_1_513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_2381_1_111 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_144 ec53021_2381_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_400 P ec53021_2381_1_70 (ec53021_2381_1_111 P) ec53021_2381_1_287 (ec53021_2381_1_505 P)

theorem ec53021_2381_1_515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2381_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53021_2381_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_222 ec53021_2381_1_238) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_457 P (ec53021_2381_1_410 P (nat_lit 2) (ec53021_2381_1_431 P))

theorem ec53021_2381_1_516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_222 ec53021_2381_1_238) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_515 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 4) (nat_lit 2) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true))

theorem ec53021_2381_1_517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (ec53021_2381_1_111 P) ec53021_2381_1_184 → @Eq.{1} Real (ec53021_2381_1_111 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec53021_2381_1_23 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_202 ec53021_2381_1_184) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_407 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec53021_2381_1_23 P)) (ec53021_2381_1_111 P) ec53021_2381_1_202 ec53021_2381_1_184 (ec53021_2381_1_509 P)

theorem ec53021_2381_1_519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) ec53021_2381_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_144 ec53021_2381_1_64) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_396 P ec53021_2381_1_64 ec53021_2381_1_13 ec53021_2381_1_276 (ec53021_2381_1_512 P)

theorem ec53021_2381_1_520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2381_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_144 ec53021_2381_1_64) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_400 P ec53021_2381_1_64 ec53021_2381_1_13 ec53021_2381_1_276 (ec53021_2381_1_512 P)

theorem ec53021_2381_1_521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) ec53021_2381_1_64 ec53021_2381_1_276 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_399 P ec53021_2381_1_64 ec53021_2381_1_13 ec53021_2381_1_276 (ec53021_2381_1_512 P)

theorem ec53021_2381_1_522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (ec53021_2381_1_281 P) ec53021_2381_1_196 → @LT.lt.{0} Real Real.instLT (ec53021_2381_1_111 P) (ec53021_2381_1_281 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_187 ec53021_2381_1_196) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_402 P (ec53021_2381_1_111 P) (ec53021_2381_1_281 P) ec53021_2381_1_187 ec53021_2381_1_196 (ec53021_2381_1_513 P)

theorem ec53021_2381_1_525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2381_1_109 P) ec53021_2381_1_12) (Nat.add ec53021_2381_1_225 ec53021_2381_1_227) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_447 P (ec53021_2381_1_396 P ec53021_2381_1_122 ec53021_2381_1_12 (ec53021_2381_1_386 P) (ec53021_2381_1_436 P))

theorem ec53021_2381_1_526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_2381_1_309) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_408 P ec53021_2381_1_309 Bool.false (nat_lit 255) (ec53021_2381_1_516 P)

theorem ec53021_2381_1_529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2381_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_144 ec53021_2381_1_52) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_400 P ec53021_2381_1_52 ec53021_2381_1_17 ec53021_2381_1_253 (ec53021_2381_1_521 P)

theorem ec53021_2381_1_530 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) ec53021_2381_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_144 ec53021_2381_1_52) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_396 P ec53021_2381_1_52 ec53021_2381_1_17 ec53021_2381_1_253 (ec53021_2381_1_521 P)

theorem ec53021_2381_1_531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) ec53021_2381_1_52 ec53021_2381_1_253 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_399 P ec53021_2381_1_52 ec53021_2381_1_17 ec53021_2381_1_253 (ec53021_2381_1_521 P)

theorem ec53021_2381_1_536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) ec53021_2381_1_104 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_144 ec53021_2381_1_24) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_396 P ec53021_2381_1_24 ec53021_2381_1_104 ec53021_2381_1_203 (ec53021_2381_1_531 P)

theorem ec53021_2381_1_537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) ec53021_2381_1_24 ec53021_2381_1_203 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_399 P ec53021_2381_1_24 ec53021_2381_1_104 ec53021_2381_1_203 (ec53021_2381_1_531 P)

theorem ec53021_2381_1_538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2381_1_104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_144 ec53021_2381_1_24) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_400 P ec53021_2381_1_24 ec53021_2381_1_104 ec53021_2381_1_203 (ec53021_2381_1_531 P)

theorem ec53021_2381_1_539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) ec53021_2381_1_355 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_313 ec53021_2381_1_355) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_401 P ec53021_2381_1_313 ec53021_2381_1_355 Bool.false Bool.false (ec53021_2381_1_526 P)

theorem ec53021_2381_1_540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2381_1_12 ec53021_2381_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_226 ec53021_2381_1_315) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_406 P ec53021_2381_1_12 ec53021_2381_1_74 ec53021_2381_1_226 ec53021_2381_1_315 (ec53021_2381_1_400 P ec53021_2381_1_122 ec53021_2381_1_12 (ec53021_2381_1_386 P) (ec53021_2381_1_436 P)) (ec53021_2381_1_455 P)

theorem ec53021_2381_1_541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_226 ec53021_2381_1_315) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_540 P ec53021_2381_1_79

theorem ec53021_2381_1_542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) ec53021_2381_1_147 ec53021_2381_1_151 → @Eq.{1} Real ec53021_2381_1_147 ec53021_2381_1_17 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_167 ec53021_2381_1_151) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_407 P ec53021_2381_1_17 ec53021_2381_1_147 ec53021_2381_1_167 ec53021_2381_1_151 (ec53021_2381_1_529 P)

theorem ec53021_2381_1_544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2381_1_115 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec53021_2381_1_49 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_221 ec53021_2381_1_233) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_470 P (ec53021_2381_1_403 P (ec53021_2381_1_49 P) ec53021_2381_1_229 (nat_lit 3) (ec53021_2381_1_396 P ec53021_2381_1_124 (ec53021_2381_1_49 P) (ec53021_2381_1_387 P) (ec53021_2381_1_432 P)))

theorem ec53021_2381_1_545 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_221 ec53021_2381_1_233) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_544 P (ec53021_2381_1_90 P).2.1

theorem ec53021_2381_1_546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) ec53021_2381_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_144 ec53021_2381_1_6) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_396 P ec53021_2381_1_6 ec53021_2381_1_32 ec53021_2381_1_163 (ec53021_2381_1_537 P)

theorem ec53021_2381_1_547 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2381_1_32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_144 ec53021_2381_1_6) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_400 P ec53021_2381_1_6 ec53021_2381_1_32 ec53021_2381_1_163 (ec53021_2381_1_537 P)

theorem ec53021_2381_1_548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P) ec53021_2381_1_6 ec53021_2381_1_163 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_399 P ec53021_2381_1_6 ec53021_2381_1_32 ec53021_2381_1_163 (ec53021_2381_1_537 P)

theorem ec53021_2381_1_549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_2381_1_104)) (Nat.mul (nat_lit 594) ec53021_2381_1_164) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_409 P ec53021_2381_1_104 ec53021_2381_1_164 (nat_lit 594) (ec53021_2381_1_538 P)

theorem ec53021_2381_1_550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) ec53021_2381_1_14 ec53021_2381_1_234 → @Eq.{1} Real ec53021_2381_1_14 ec53021_2381_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_164 ec53021_2381_1_234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_407 P ec53021_2381_1_104 ec53021_2381_1_14 ec53021_2381_1_164 ec53021_2381_1_234 (ec53021_2381_1_538 P)

theorem ec53021_2381_1_551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_2381_1_339) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_408 P ec53021_2381_1_339 Bool.false (nat_lit 255) (ec53021_2381_1_541 P)

theorem ec53021_2381_1_553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_2381_1_307) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_408 P ec53021_2381_1_307 Bool.false (nat_lit 255) (ec53021_2381_1_545 P)

theorem ec53021_2381_1_554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) ec53021_2381_1_147 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_2381_1_144 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_396 P (nat_lit 1) ec53021_2381_1_147 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 284144)) (ec53021_2381_1_548 P)

theorem ec53021_2381_1_555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 284144) ec53021_2381_1_144 (ec53021_2381_1_394 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_2381_1_147) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_2381_1_144 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_400 P (nat_lit 1) ec53021_2381_1_147 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 284144)) (ec53021_2381_1_548 P)

theorem ec53021_2381_1_556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) ec53021_2381_1_104 ec53021_2381_1_165 → @Eq.{1} Real ec53021_2381_1_104 ec53021_2381_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_155 ec53021_2381_1_165) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_407 P ec53021_2381_1_32 ec53021_2381_1_104 ec53021_2381_1_155 ec53021_2381_1_165 (ec53021_2381_1_547 P)

theorem ec53021_2381_1_557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) ec53021_2381_1_42 ec53021_2381_1_245 → @LE.le.{0} Real Real.instLE ec53021_2381_1_113 ec53021_2381_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_171 ec53021_2381_1_245) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_404 P ec53021_2381_1_113 ec53021_2381_1_42 ec53021_2381_1_171 ec53021_2381_1_245 (ec53021_2381_1_549 P)

theorem ec53021_2381_1_559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) ec53021_2381_1_292 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_340 ec53021_2381_1_292) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_401 P ec53021_2381_1_340 ec53021_2381_1_292 Bool.false Bool.false (ec53021_2381_1_551 P)

theorem ec53021_2381_1_560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2381_1_13 ec53021_2381_1_35 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_247 ec53021_2381_1_176) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_407 P ec53021_2381_1_35 ec53021_2381_1_13 ec53021_2381_1_247 ec53021_2381_1_176 (ec53021_2381_1_409 P ec53021_2381_1_11 ec53021_2381_1_243 (nat_lit 10) (ec53021_2381_1_400 P ec53021_2381_1_136 ec53021_2381_1_11 (ec53021_2381_1_392 P) (ec53021_2381_1_397 P))) (ec53021_2381_1_519 P)

theorem ec53021_2381_1_561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_247 ec53021_2381_1_176) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_560 P ec53021_2381_1_54

theorem ec53021_2381_1_562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2381_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add (nat_lit 0) ec53021_2381_1_158) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_402 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_2381_1_32 (nat_lit 0) ec53021_2381_1_158 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_2381_1_398 P)) (ec53021_2381_1_546 P)

theorem ec53021_2381_1_563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add (nat_lit 0) ec53021_2381_1_158) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_562 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec53021_2381_1_564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) ec53021_2381_1_299 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_308 ec53021_2381_1_299) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_401 P ec53021_2381_1_308 ec53021_2381_1_299 Bool.false Bool.false (ec53021_2381_1_553 P)

theorem ec53021_2381_1_565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (ec53021_2381_1_23 P) ec53021_2381_1_192 → @LE.le.{0} Real Real.instLE ec53021_2381_1_147 (ec53021_2381_1_23 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_152 ec53021_2381_1_192) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_404 P ec53021_2381_1_147 (ec53021_2381_1_23 P) ec53021_2381_1_152 ec53021_2381_1_192 (ec53021_2381_1_555 P)

theorem ec53021_2381_1_566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_2381_1_303) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_408 P ec53021_2381_1_303 Bool.false (nat_lit 255) (ec53021_2381_1_561 P)

theorem ec53021_2381_1_567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.mul (Nat.succ (nat_lit 5437)) ec53021_2381_1_162) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_408 P ec53021_2381_1_162 Bool.true (nat_lit 5437) (ec53021_2381_1_563 P)

theorem ec53021_2381_1_568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2381_1_115 P) ec53021_2381_1_15) (Nat.add ec53021_2381_1_213 ec53021_2381_1_223) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_469 P (ec53021_2381_1_451 P)

theorem ec53021_2381_1_569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec53021_2381_1_49 P) (ec53021_2381_1_23 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_230 ec53021_2381_1_192) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_404 P (ec53021_2381_1_49 P) (ec53021_2381_1_23 P) ec53021_2381_1_230 ec53021_2381_1_192 (ec53021_2381_1_400 P ec53021_2381_1_124 (ec53021_2381_1_49 P) (ec53021_2381_1_387 P) (ec53021_2381_1_432 P)) (ec53021_2381_1_504 P)

theorem ec53021_2381_1_570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec53021_2381_1_113 ec53021_2381_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_171 ec53021_2381_1_245) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_557 P (ec53021_2381_1_411 P (nat_lit 256) (ec53021_2381_1_425 P))

theorem ec53021_2381_1_571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_171 ec53021_2381_1_245) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_570 P ec53021_2381_1_80

theorem ec53021_2381_1_572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2381_1_41 ec53021_2381_1_13)) (Nat.add ec53021_2381_1_241 ec53021_2381_1_175) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_2381_1_398 P) ec53021_2381_1_41 ec53021_2381_1_13 ec53021_2381_1_241 ec53021_2381_1_175 (ec53021_2381_1_409 P ec53021_2381_1_14 ec53021_2381_1_235 (nat_lit 10) (ec53021_2381_1_400 P ec53021_2381_1_128 ec53021_2381_1_14 (ec53021_2381_1_389 P) (ec53021_2381_1_429 P))) (ec53021_2381_1_520 P)

theorem ec53021_2381_1_574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.mul (Nat.succ (nat_lit 6)) ec53021_2381_1_300) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_408 P ec53021_2381_1_300 Bool.false (nat_lit 6) (ec53021_2381_1_571 P)

theorem ec53021_2381_1_575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2381_1_14 ec53021_2381_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_164 ec53021_2381_1_234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_550 P (ec53021_2381_1_431 P)

theorem ec53021_2381_1_576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_164 ec53021_2381_1_234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_575 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec53021_2381_1_577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) ec53021_2381_1_17 ec53021_2381_1_168 → @Eq.{1} Real ec53021_2381_1_17 ec53021_2381_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_298 ec53021_2381_1_168) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_407 P ec53021_2381_1_69 ec53021_2381_1_17 ec53021_2381_1_298 ec53021_2381_1_168 (ec53021_2381_1_572 P)

theorem ec53021_2381_1_579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.mul (Nat.succ (nat_lit 1279)) ec53021_2381_1_289) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_408 P ec53021_2381_1_289 Bool.false (nat_lit 1279) (ec53021_2381_1_576 P)

theorem ec53021_2381_1_581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2381_1_109 P) (ec53021_2381_1_48 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_224 ec53021_2381_1_197) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_446 P (ec53021_2381_1_510 P)

theorem ec53021_2381_1_586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_2381_1_398 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2381_1_188 P) (ec53021_2381_1_181 P)) (Nat.add ec53021_2381_1_207 ec53021_2381_1_209) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_493 P (ec53021_2381_1_474 P)

theorem ec53021_2381_1_591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2381_1_181 P) (ec53021_2381_1_121 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_212 ec53021_2381_1_306) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_486 P (ec53021_2381_1_525 P)

theorem ec53021_2381_1_592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec53021_2381_1_111 P) (ec53021_2381_1_281 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_187 ec53021_2381_1_196) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_522 P (ec53021_2381_1_495 P)

theorem ec53021_2381_1_595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2381_1_111 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec53021_2381_1_23 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_202 ec53021_2381_1_184) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_517 P (ec53021_2381_1_511 P)

theorem ec53021_2381_1_597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_318 ec53021_2381_1_304) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_401 P ec53021_2381_1_318 ec53021_2381_1_304 Bool.false Bool.false (ec53021_2381_1_408 P ec53021_2381_1_317 Bool.false (nat_lit 255) (ec53021_2381_1_406 P ec53021_2381_1_16 ec53021_2381_1_37 ec53021_2381_1_237 ec53021_2381_1_244 (ec53021_2381_1_400 P ec53021_2381_1_132 ec53021_2381_1_16 (ec53021_2381_1_390 P) (ec53021_2381_1_424 P)) (ec53021_2381_1_411 P (nat_lit 3) (ec53021_2381_1_425 P)) ec53021_2381_1_55)) (ec53021_2381_1_574 P)

theorem ec53021_2381_1_601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) ec53021_2381_1_360 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_349 ec53021_2381_1_360) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_401 P ec53021_2381_1_349 ec53021_2381_1_360 Bool.false Bool.false (ec53021_2381_1_597 P)

theorem ec53021_2381_1_602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec53021_2381_1_147 (ec53021_2381_1_23 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_152 ec53021_2381_1_192) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_565 P (ec53021_2381_1_504 P)

theorem ec53021_2381_1_603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2381_1_188 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2381_1_115 P) ec53021_2381_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_205 ec53021_2381_1_301) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_494 P (ec53021_2381_1_568 P)

theorem ec53021_2381_1_605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_152 ec53021_2381_1_192) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_602 P (ec53021_2381_1_422 P)

theorem ec53021_2381_1_608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_2381_1_271) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_408 P ec53021_2381_1_271 Bool.false (nat_lit 255) (ec53021_2381_1_605 P)

theorem ec53021_2381_1_610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2381_1_147 ec53021_2381_1_17 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_167 ec53021_2381_1_151) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_542 P (ec53021_2381_1_554 P)

theorem ec53021_2381_1_611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2381_1_104 ec53021_2381_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_155 ec53021_2381_1_165) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_556 P (ec53021_2381_1_536 P)

theorem ec53021_2381_1_612 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_155 ec53021_2381_1_165) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_611 P ec53021_2381_1_131

theorem ec53021_2381_1_613 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_167 ec53021_2381_1_151) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_610 P ec53021_2381_1_236

theorem ec53021_2381_1_615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) ec53021_2381_1_330 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_274 ec53021_2381_1_330) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_401 P ec53021_2381_1_274 ec53021_2381_1_330 Bool.false Bool.false (ec53021_2381_1_608 P)

theorem ec53021_2381_1_616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.mul (Nat.succ (nat_lit 5437)) ec53021_2381_1_262) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_408 P ec53021_2381_1_262 Bool.false (nat_lit 5437) (ec53021_2381_1_612 P)

theorem ec53021_2381_1_617 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_2381_1_261) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_408 P ec53021_2381_1_261 Bool.false (nat_lit 255) (ec53021_2381_1_613 P)

theorem ec53021_2381_1_619 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) ec53021_2381_1_284 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_266 ec53021_2381_1_284) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_401 P ec53021_2381_1_266 ec53021_2381_1_284 Bool.false Bool.false (ec53021_2381_1_616 P)

theorem ec53021_2381_1_620 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) ec53021_2381_1_352 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_267 ec53021_2381_1_352) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_401 P ec53021_2381_1_267 ec53021_2381_1_352 Bool.false Bool.false (ec53021_2381_1_617 P)

theorem ec53021_2381_1_621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_2381_1_281 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_2381_1_188 P) (ec53021_2381_1_181 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_200 ec53021_2381_1_288) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_506 P (ec53021_2381_1_586 P)

theorem ec53021_2381_1_622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_2381_1_17 ec53021_2381_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_298 ec53021_2381_1_168) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_577 P (ec53021_2381_1_530 P)

theorem ec53021_2381_1_623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_298 ec53021_2381_1_168) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_622 P ec53021_2381_1_78

theorem ec53021_2381_1_624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.mul (Nat.succ (nat_lit 255)) ec53021_2381_1_324) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_408 P ec53021_2381_1_324 Bool.false (nat_lit 255) (ec53021_2381_1_623 P)

theorem ec53021_2381_1_625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) ec53021_2381_1_305 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_328 ec53021_2381_1_305) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_401 P ec53021_2381_1_328 ec53021_2381_1_305 Bool.false Bool.false (ec53021_2381_1_624 P)

theorem ec53021_2381_1_626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_340 ec53021_2381_1_292) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_559 P (ec53021_2381_1_579 P)

theorem ec53021_2381_1_632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_313 ec53021_2381_1_355) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_539 P (ec53021_2381_1_626 P)

theorem ec53021_2381_1_633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_328 ec53021_2381_1_305) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_625 P (ec53021_2381_1_566 P)

theorem ec53021_2381_1_638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_267 ec53021_2381_1_352) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_620 P (ec53021_2381_1_633 P)

theorem ec53021_2381_1_642 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_349 ec53021_2381_1_360) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_601 P (ec53021_2381_1_638 P)

theorem ec53021_2381_1_643 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) ec53021_2381_1_395 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_2381_1_398 P) (Nat.add ec53021_2381_1_391 ec53021_2381_1_395) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_2381_1_401 P ec53021_2381_1_391 ec53021_2381_1_395 Bool.false Bool.true (ec53021_2381_1_642 P)

theorem ec53021_2381_1_650 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec53021_2381_1_278 P) (ec53021_2381_1_102 P)) → @LT.lt.{0} Real Real.instLT (ec53021_2381_1_102 P) (ec53021_2381_1_278 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec53021_2381_1_278 P) (ec53021_2381_1_102 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53021_2381_1_278 P) (ec53021_2381_1_102 P) h

/-! ## Assembling on common lists -/

/-! ## Invoking the construction at sufficiently large q -/

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


