-- Prove2me | Definitions.hex_f4.hex_d5.Def_OAIQ844VE587
-- name    : OAIQ844VE587
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T08:32:27.122749+00:00
-- url     : https://prove2.me/theorems/f4d5b674-f6f1-57b5-8933-f18f46c6b752
-- title:
--   Definitions bundle OAIQ844VE587 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 512 declarations of OpenAI's Lean: 261 definitions and 251 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_1001`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_1004`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_142`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_146`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_147`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_151`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_153`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_160`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_161`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_164`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_166`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_168`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_171`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_175`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_176`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_179`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_182`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_188`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_189`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_191`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_192`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_198`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3611_1_205` and 221 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_NetworkExistence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/NetworkExistence.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE576` of this split.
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

variable {P} (r : Plan P)

namespace Plan

theorem ec53021_3611_1_4 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1

theorem ec53021_3611_1_27 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

theorem ec53021_3611_1_29 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3611_1_27 P).1

theorem ec53021_3611_1_36 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 220) (@instOfNatAtLeastTwo.{0} Real (nat_lit 220) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 219) (instOfNatNat (nat_lit 219))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 218) (instOfNatNat (nat_lit 218)))))))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.rate P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.rate_lo P C i

theorem ec53021_3611_1_40 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec53021_3611_1_6 P r))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53021_3611_1_6 P r))) (ec53021_3611_1_6 P r)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53021_3611_1_6 P r)

theorem ec53021_3611_1_63 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_16 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3611_1_16 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_16 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3611_1_16 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3611_1_16 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_16 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_16 P) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_16 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3611_1_16 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53021_3611_1_16 P)

@[reducible] noncomputable def ec53021_3611_1_66 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_59

@[reducible] noncomputable def ec53021_3611_1_75 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_59

@[reducible] noncomputable def ec53021_3611_1_76 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_53

@[reducible] noncomputable def ec53021_3611_1_79 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_48

@[reducible] noncomputable def ec53021_3611_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_48

@[reducible] noncomputable def ec53021_3611_1_93 :
    Nat :=
  ec53021_3611_1_75 (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_97 :
    Nat :=
  ec53021_3611_1_79 (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_98 :
    Nat :=
  ec53021_3611_1_66 (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_103 :
    Nat :=
  ec53021_3611_1_83 (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_105 :
    Nat :=
  ec53021_3611_1_76 (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_107 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_100

theorem ec53021_3611_1_110 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 4) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3611_1_38 (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

@[reducible] noncomputable def ec53021_3611_1_113 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_94

@[reducible] noncomputable def ec53021_3611_1_115 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_100

@[reducible] noncomputable def ec53021_3611_1_116 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_85

@[reducible] noncomputable def ec53021_3611_1_122 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_85

@[reducible] noncomputable def ec53021_3611_1_124 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_91

@[reducible] noncomputable def ec53021_3611_1_127 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_94

@[reducible] noncomputable def ec53021_3611_1_129 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_91

@[reducible] noncomputable def ec53021_3611_1_130 :
    Nat :=
  ec53021_3611_1_113 (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_133 :
    Nat :=
  ec53021_3611_1_122 (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_137 :
    Nat :=
  ec53021_3611_1_124 (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_138 :
    Nat :=
  ec53021_3611_1_83 ec53021_3611_1_1

@[reducible] noncomputable def ec53021_3611_1_140 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3611_1_98

theorem ec53021_3611_1_141 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53021_3611_1_100) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3611_1_100 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_100 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec53021_3611_1_100

@[reducible] noncomputable def ec53021_3611_1_142 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3611_1_103

@[reducible] noncomputable def ec53021_3611_1_143 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec53021_3611_1_93

@[reducible] noncomputable def ec53021_3611_1_146 :
    Nat :=
  ec53021_3611_1_107 (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_147 :
    Nat :=
  Nat.mul (nat_lit 64) ec53021_3611_1_97

theorem ec53021_3611_1_148 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53021_3611_1_100) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec53021_3611_1_100

theorem ec53021_3611_1_150 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53021_3611_1_100), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 s ec53021_3611_1_100 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec53021_3611_1_100

@[reducible] noncomputable def ec53021_3611_1_151 :
    Nat :=
  ec53021_3611_1_127 (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_152 :
    Nat :=
  ec53021_3611_1_129 (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_153 :
    Nat :=
  ec53021_3611_1_116 (nat_lit 1)

theorem ec53021_3611_1_158 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec53021_3611_1_100) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3611_1_100 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_100 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec53021_3611_1_100

@[reducible] noncomputable def ec53021_3611_1_160 :
    Nat :=
  ec53021_3611_1_66 ec53021_3611_1_2

@[reducible] noncomputable def ec53021_3611_1_161 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_144

@[reducible] noncomputable def ec53021_3611_1_164 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_144

@[reducible] noncomputable def ec53021_3611_1_166 :
    Nat :=
  ec53021_3611_1_164 (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_168 :
    Nat :=
  ec53021_3611_1_127 ec53021_3611_1_10

@[reducible] noncomputable def ec53021_3611_1_171 :
    Nat :=
  ec53021_3611_1_124 ec53021_3611_1_13

theorem ec53021_3611_1_172 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_67 P C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_9 P r) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_67 P C) (ec53021_3611_1_9 P r))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_67 P C) → @LT.lt.{0} Real Real.instLT (ec53021_3611_1_9 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_67 P C) (ec53021_3611_1_9 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3611_1_67 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_9 P r) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_67 P C) (ec53021_3611_1_9 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3611_1_67 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec53021_3611_1_9 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_67 P C) (ec53021_3611_1_9 P r))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_67 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_9 P r) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_67 P C) (ec53021_3611_1_9 P r))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_67 P C) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_9 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_67 P C) (ec53021_3611_1_9 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3611_1_67 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_9 P r) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_67 P C) (ec53021_3611_1_9 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3611_1_67 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_9 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_67 P C) (ec53021_3611_1_9 P r))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_67 P C) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_67 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_67 P C) (ec53021_3611_1_9 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_9 P r) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_9 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_67 P C) (ec53021_3611_1_9 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_67 P C) (ec53021_3611_1_9 P r)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_67 P C) (ec53021_3611_1_9 P r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_67 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_9 P r)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_67 P C) (ec53021_3611_1_9 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_67 P C) (ec53021_3611_1_9 P r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_67 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_9 P r)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53021_3611_1_67 P C) (ec53021_3611_1_9 P r)

@[reducible] noncomputable def ec53021_3611_1_175 :
    Nat :=
  ec53021_3611_1_129 ec53021_3611_1_13

@[reducible] noncomputable def ec53021_3611_1_176 :
    Nat :=
  Nat.mul (nat_lit 20493) ec53021_3611_1_152

@[reducible] noncomputable def ec53021_3611_1_179 :
    Nat :=
  ec53021_3611_1_116 ec53021_3611_1_17

@[reducible] noncomputable def ec53021_3611_1_182 :
    Nat :=
  Nat.mul (nat_lit 69) ec53021_3611_1_151

@[reducible] noncomputable def ec53021_3611_1_188 :
    Nat :=
  ec53021_3611_1_122 ec53021_3611_1_17

@[reducible] noncomputable def ec53021_3611_1_189 :
    Nat :=
  ec53021_3611_1_161 (nat_lit 1)

@[reducible] noncomputable def ec53021_3611_1_191 :
    Nat :=
  ec53021_3611_1_113 ec53021_3611_1_10

@[reducible] noncomputable def ec53021_3611_1_192 :
    Nat :=
  Nat.mul (nat_lit 69) ec53021_3611_1_153

@[reducible] noncomputable def ec53021_3611_1_198 :
    Nat :=
  ec53021_3611_1_115 ec53021_3611_1_14

@[reducible] noncomputable def ec53021_3611_1_205 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec53021_3611_1_140

@[reducible] noncomputable def ec53021_3611_1_206 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec53021_3611_1_142

@[reducible] noncomputable def ec53021_3611_1_209 :
    Nat :=
  ec53021_3611_1_113 ec53021_3611_1_58

@[reducible] noncomputable def ec53021_3611_1_212 :
    Nat :=
  ec53021_3611_1_107 ec53021_3611_1_47

@[reducible] noncomputable def ec53021_3611_1_213 :
    Nat :=
  ec53021_3611_1_129 ec53021_3611_1_51

@[reducible] noncomputable def ec53021_3611_1_214 :
    Nat :=
  ec53021_3611_1_164 ec53021_3611_1_20

@[reducible] noncomputable def ec53021_3611_1_215 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_3611_1_175

@[reducible] noncomputable def ec53021_3611_1_217 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3611_1_191

@[reducible] noncomputable def ec53021_3611_1_219 :
    Nat :=
  ec53021_3611_1_127 ec53021_3611_1_58

@[reducible] noncomputable def ec53021_3611_1_222 :
    Nat :=
  ec53021_3611_1_124 ec53021_3611_1_51

@[reducible] noncomputable def ec53021_3611_1_223 :
    Nat :=
  Nat.mul (nat_lit 12800) ec53021_3611_1_171

@[reducible] noncomputable def ec53021_3611_1_226 :
    Nat :=
  ec53021_3611_1_122 ec53021_3611_1_62

@[reducible] noncomputable def ec53021_3611_1_227 :
    Nat :=
  Nat.mul (nat_lit 69) ec53021_3611_1_189

@[reducible] noncomputable def ec53021_3611_1_232 :
    Nat :=
  ec53021_3611_1_116 ec53021_3611_1_62

@[reducible] noncomputable def ec53021_3611_1_233 :
    Nat :=
  Nat.mul (nat_lit 3519) ec53021_3611_1_198

@[reducible] noncomputable def ec53021_3611_1_234 :
    Nat :=
  ec53021_3611_1_161 ec53021_3611_1_20

@[reducible] noncomputable def ec53021_3611_1_235 :
    Nat :=
  ec53021_3611_1_115 ec53021_3611_1_47

@[reducible] noncomputable def ec53021_3611_1_236 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3611_1_188

@[reducible] noncomputable def ec53021_3611_1_237 :
    Nat :=
  Nat.mul (nat_lit 61479) ec53021_3611_1_189

theorem ec53021_3611_1_238 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_16 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3611_1_16 P) ec53021_3611_1_50)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3611_1_16 P) ec53021_3611_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_3611_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_16 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_16 P) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_16 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3611_1_16 P) ec53021_3611_1_50) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3611_1_63 P ec53021_3611_1_50 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec53021_3611_1_239 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_16 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3611_1_16 P) ec53021_3611_1_60)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3611_1_16 P) ec53021_3611_1_60)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_3611_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_16 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_16 P) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_16 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3611_1_16 P) ec53021_3611_1_60) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3611_1_63 P ec53021_3611_1_60 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec53021_3611_1_240 :
    Nat → Nat :=
  Nat.add ec53021_3611_1_235

theorem ec53021_3611_1_242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3611_1_16 P) ec53021_3611_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_3611_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_16 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3611_1_238 P).2.1

theorem ec53021_3611_1_243 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3611_1_16 P) ec53021_3611_1_60)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53021_3611_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_16 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3611_1_239 P).2.1

@[reducible] noncomputable def ec53021_3611_1_245 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3611_1_212

@[reducible] noncomputable def ec53021_3611_1_248 :
    Nat :=
  ec53021_3611_1_161 ec53021_3611_1_49

@[reducible] noncomputable def ec53021_3611_1_249 :
    Nat :=
  ec53021_3611_1_164 ec53021_3611_1_49

@[reducible] noncomputable def ec53021_3611_1_253 :
    Nat :=
  Nat.mul (nat_lit 594) ec53021_3611_1_232

@[reducible] noncomputable def ec53021_3611_1_256 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3611_1_226

@[reducible] noncomputable def ec53021_3611_1_260 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_3611_1_248

@[reducible] noncomputable def ec53021_3611_1_262 :
    Nat :=
  ec53021_3611_1_161 ec53021_3611_1_88

@[reducible] noncomputable def ec53021_3611_1_265 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3611_1_249

@[reducible] noncomputable def ec53021_3611_1_269 :
    Nat :=
  ec53021_3611_1_164 ec53021_3611_1_88

@[reducible] noncomputable def ec53021_3611_1_279 :
    Nat :=
  Nat.add ec53021_3611_1_143 ec53021_3611_1_160

@[reducible] noncomputable def ec53021_3611_1_282 :
    Nat :=
  Nat.mul (nat_lit 6400) ec53021_3611_1_269

@[reducible] noncomputable def ec53021_3611_1_283 :
    Nat :=
  Nat.add ec53021_3611_1_147 ec53021_3611_1_138

theorem ec53021_3611_1_300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_258 P r C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_41 P r) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_258 P r C) (ec53021_3611_1_41 P r))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_258 P r C) → @LT.lt.{0} Real Real.instLT (ec53021_3611_1_41 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_258 P r C) (ec53021_3611_1_41 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3611_1_258 P r C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_41 P r) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_258 P r C) (ec53021_3611_1_41 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3611_1_258 P r C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec53021_3611_1_41 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_258 P r C) (ec53021_3611_1_41 P r))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_258 P r C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_41 P r) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_258 P r C) (ec53021_3611_1_41 P r))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_258 P r C) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_41 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_258 P r C) (ec53021_3611_1_41 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3611_1_258 P r C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_41 P r) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_258 P r C) (ec53021_3611_1_41 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3611_1_258 P r C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_41 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_258 P r C) (ec53021_3611_1_41 P r))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_258 P r C) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_258 P r C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_258 P r C) (ec53021_3611_1_41 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_41 P r) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_41 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_258 P r C) (ec53021_3611_1_41 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_258 P r C) (ec53021_3611_1_41 P r)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_258 P r C) (ec53021_3611_1_41 P r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_258 P r C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_41 P r)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_258 P r C) (ec53021_3611_1_41 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_258 P r C) (ec53021_3611_1_41 P r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_258 P r C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_41 P r)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53021_3611_1_258 P r C) (ec53021_3611_1_41 P r)

@[reducible] noncomputable def ec53021_3611_1_302 :
    Nat :=
  ec53021_3611_1_240 ec53021_3611_1_146

@[reducible] noncomputable def ec53021_3611_1_313 :
    Nat :=
  Nat.add ec53021_3611_1_176 ec53021_3611_1_223

@[reducible] noncomputable def ec53021_3611_1_315 :
    Nat :=
  Nat.add ec53021_3611_1_182 ec53021_3611_1_217

@[reducible] noncomputable def ec53021_3611_1_319 :
    Nat :=
  Nat.add ec53021_3611_1_168 ec53021_3611_1_209

@[reducible] noncomputable def ec53021_3611_1_323 :
    Nat :=
  ec53021_3611_1_22 ec53021_3611_1_302

@[reducible] noncomputable def ec53021_3611_1_332 :
    Nat :=
  Nat.add ec53021_3611_1_192 ec53021_3611_1_256

@[reducible] noncomputable def ec53021_3611_1_333 :
    Nat :=
  Nat.add ec53021_3611_1_215 ec53021_3611_1_222

theorem ec53021_3611_1_336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec53021_3611_1_297) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53021_3611_1_297 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

@[reducible] noncomputable def ec53021_3611_1_337 :
    Nat :=
  ec53021_3611_1_5 ec53021_3611_1_319

@[reducible] noncomputable def ec53021_3611_1_338 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec53021_3611_1_313

@[reducible] noncomputable def ec53021_3611_1_343 :
    Nat :=
  Nat.add ec53021_3611_1_253 ec53021_3611_1_236

@[reducible] noncomputable def ec53021_3611_1_347 :
    Nat :=
  Nat.add ec53021_3611_1_233 ec53021_3611_1_245

theorem ec53021_3611_1_351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec53021_3611_1_272 (ec53021_3611_1_45 P)) (ec53021_3611_1_45 P) Bool.false (nat_lit 64) (nat_lit 1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_3611_1_272 (ec53021_3611_1_45 P) Bool.false (nat_lit 64) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 64))

@[reducible] noncomputable def ec53021_3611_1_354 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec53021_3611_1_332

@[reducible] noncomputable def ec53021_3611_1_355 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec53021_3611_1_333

@[reducible] noncomputable def ec53021_3611_1_362 :
    Nat :=
  Nat.add ec53021_3611_1_227 ec53021_3611_1_265

@[reducible] noncomputable def ec53021_3611_1_368 :
    Nat :=
  ec53021_3611_1_5 ec53021_3611_1_343

theorem ec53021_3611_1_369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec53021_3611_1_365 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53021_3611_1_365 P))) (ec53021_3611_1_365 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53021_3611_1_365 P)

theorem ec53021_3611_1_374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec53021_3611_1_357 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53021_3611_1_357 P))) (ec53021_3611_1_357 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53021_3611_1_357 P)

@[reducible] noncomputable def ec53021_3611_1_381 :
    Nat :=
  Nat.add ec53021_3611_1_237 ec53021_3611_1_282

theorem ec53021_3611_1_384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec53021_3611_1_363 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_363 P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_363 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec53021_3611_1_363 P))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3611_1_363 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec53021_3611_1_363 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_363 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec53021_3611_1_363 P))) (@LE.le.{0} Real Real.instLE (ec53021_3611_1_363 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec53021_3611_1_363 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec53021_3611_1_363 P)

@[reducible] noncomputable def ec53021_3611_1_387 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec53021_3611_1_362

@[reducible] noncomputable def ec53021_3611_1_394 :
    Nat :=
  Nat.add ec53021_3611_1_260 ec53021_3611_1_262

theorem ec53021_3611_1_398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_371 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_371 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_371 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_371 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3611_1_371 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_371 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3611_1_371 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_371 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_371 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_371 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_371 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_371 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3611_1_371 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_371 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3611_1_371 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_371 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_371 P) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_371 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_371 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_371 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_371 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_371 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_371 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_371 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_371 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_371 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53021_3611_1_371 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec53021_3611_1_399 :
    Nat :=
  ec53021_3611_1_5 ec53021_3611_1_381

theorem ec53021_3611_1_402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_370 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_370 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_370 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_370 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3611_1_370 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_370 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3611_1_370 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_370 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_370 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_370 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_370 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_370 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3611_1_370 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_370 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3611_1_370 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_370 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_370 P) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_370 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_370 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_370 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_370 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_370 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_370 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_370 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_370 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_370 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53021_3611_1_370 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec53021_3611_1_412 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_405

@[reducible] noncomputable def ec53021_3611_1_414 :
    Nat :=
  ec53021_3611_1_412 (nat_lit 1)

theorem ec53021_3611_1_418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_389 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_6 P r) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_389 P) (ec53021_3611_1_6 P r))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_389 P) → @LT.lt.{0} Real Real.instLT (ec53021_3611_1_6 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_389 P) (ec53021_3611_1_6 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3611_1_389 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_6 P r) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_389 P) (ec53021_3611_1_6 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3611_1_389 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec53021_3611_1_6 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_389 P) (ec53021_3611_1_6 P r))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_389 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_6 P r) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_389 P) (ec53021_3611_1_6 P r))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_389 P) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_6 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_389 P) (ec53021_3611_1_6 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3611_1_389 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_6 P r) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_389 P) (ec53021_3611_1_6 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3611_1_389 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_6 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_389 P) (ec53021_3611_1_6 P r))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_389 P) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_389 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_389 P) (ec53021_3611_1_6 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_6 P r) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_6 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_389 P) (ec53021_3611_1_6 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_389 P) (ec53021_3611_1_6 P r)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_389 P) (ec53021_3611_1_6 P r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_389 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_6 P r)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_389 P) (ec53021_3611_1_6 P r)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_389 P) (ec53021_3611_1_6 P r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_389 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_6 P r)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53021_3611_1_389 P) (ec53021_3611_1_6 P r)

theorem ec53021_3611_1_419 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53021_3611_1_91 ec53021_3611_1_366 ec53021_3611_1_91 ec53021_3611_1_366 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec53021_3611_1_91 ec53021_3611_1_366

theorem ec53021_3611_1_420 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53021_3611_1_91 ec53021_3611_1_366 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec53021_3611_1_91 ec53021_3611_1_366) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_91 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec53021_3611_1_91 ec53021_3611_1_366

theorem ec53021_3611_1_421 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53021_3611_1_91 ec53021_3611_1_366 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec53021_3611_1_91 ec53021_3611_1_366) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_91 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec53021_3611_1_91 ec53021_3611_1_366

theorem ec53021_3611_1_423 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53021_3611_1_91 ec53021_3611_1_366 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53021_3611_1_91 ec53021_3611_1_366 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec53021_3611_1_91 ec53021_3611_1_366

@[reducible] noncomputable def ec53021_3611_1_424 :
    Nat :=
  Nat.mul (nat_lit 69) ec53021_3611_1_414

@[reducible] noncomputable def ec53021_3611_1_426 :
    Nat :=
  ec53021_3611_1_412 ec53021_3611_1_19

theorem ec53021_3611_1_429 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_422 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_422 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53021_3611_1_422

theorem ec53021_3611_1_435 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_422 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_422 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_3611_1_422

theorem ec53021_3611_1_438 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3611_1_422 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3611_1_422 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_3611_1_422

@[reducible] noncomputable def ec53021_3611_1_447 :
    Nat :=
  ec53021_3611_1_412 ec53021_3611_1_55

@[reducible] noncomputable def ec53021_3611_1_470 :
    Nat :=
  ec53021_3611_1_412 ec53021_3611_1_96

@[reducible] noncomputable def ec53021_3611_1_486 :
    Nat :=
  ec53021_3611_1_412 ec53021_3611_1_145

theorem ec53021_3611_1_487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec53021_3611_1_474 P r))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53021_3611_1_474 P r))) (ec53021_3611_1_474 P r)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53021_3611_1_474 P r)

theorem ec53021_3611_1_491 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_3611_1_59 ec53021_3611_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53021_3611_1_59 ec53021_3611_1_437) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_59 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec53021_3611_1_59 ec53021_3611_1_437

theorem ec53021_3611_1_494 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_3611_1_59 ec53021_3611_1_437 ec53021_3611_1_59 ec53021_3611_1_437 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec53021_3611_1_59 ec53021_3611_1_437

theorem ec53021_3611_1_495 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_3611_1_59 ec53021_3611_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec53021_3611_1_59 ec53021_3611_1_437) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_59 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec53021_3611_1_59 ec53021_3611_1_437

@[reducible] noncomputable def ec53021_3611_1_497 :
    Nat :=
  Nat.mul (nat_lit 594) ec53021_3611_1_486

@[reducible] noncomputable def ec53021_3611_1_498 :
    Nat :=
  ec53021_3611_1_412 ec53021_3611_1_181

@[reducible] noncomputable def ec53021_3611_1_500 :
    Nat :=
  Nat.mul (nat_lit 4) ec53021_3611_1_486

theorem ec53021_3611_1_501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_440 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_67 P C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_440 P) (ec53021_3611_1_67 P C))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_440 P) → @LT.lt.{0} Real Real.instLT (ec53021_3611_1_67 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_440 P) (ec53021_3611_1_67 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3611_1_440 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_67 P C) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_440 P) (ec53021_3611_1_67 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3611_1_440 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec53021_3611_1_67 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_440 P) (ec53021_3611_1_67 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_440 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_67 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_440 P) (ec53021_3611_1_67 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_440 P) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_67 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_440 P) (ec53021_3611_1_67 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3611_1_440 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_67 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_440 P) (ec53021_3611_1_67 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3611_1_440 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_67 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_440 P) (ec53021_3611_1_67 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_440 P) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_440 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_440 P) (ec53021_3611_1_67 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_67 P C) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_67 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_440 P) (ec53021_3611_1_67 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_440 P) (ec53021_3611_1_67 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_440 P) (ec53021_3611_1_67 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_440 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_67 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_440 P) (ec53021_3611_1_67 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_440 P) (ec53021_3611_1_67 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_440 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_67 P C)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53021_3611_1_440 P) (ec53021_3611_1_67 P C)

@[reducible] noncomputable def ec53021_3611_1_502 :
    Nat :=
  Nat.add ec53021_3611_1_394 ec53021_3611_1_214

@[reducible] noncomputable def ec53021_3611_1_508 :
    Nat :=
  ec53021_3611_1_412 ec53021_3611_1_230

@[reducible] noncomputable def ec53021_3611_1_513 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510

@[reducible] noncomputable def ec53021_3611_1_514 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec53021_3611_1_502

@[reducible] noncomputable def ec53021_3611_1_515 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510

@[reducible] noncomputable def ec53021_3611_1_516 :
    Nat :=
  ec53021_3611_1_412 ec53021_3611_1_250

theorem ec53021_3611_1_518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec53021_3611_1_48 (ec53021_3611_1_476 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec53021_3611_1_48 (ec53021_3611_1_476 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_48 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 260) ec53021_3611_1_48 (ec53021_3611_1_476 P)

theorem ec53021_3611_1_519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec53021_3611_1_48 (ec53021_3611_1_476 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec53021_3611_1_48 (ec53021_3611_1_476 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_48 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 260) ec53021_3611_1_48 (ec53021_3611_1_476 P)

@[reducible] noncomputable def ec53021_3611_1_521 :
    Nat :=
  ec53021_3611_1_515 (nat_lit 1)

theorem ec53021_3611_1_523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec53021_3611_1_48 (ec53021_3611_1_476 P) ec53021_3611_1_48 (ec53021_3611_1_476 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 260) ec53021_3611_1_48 (ec53021_3611_1_476 P)

@[reducible] noncomputable def ec53021_3611_1_524 :
    Nat :=
  ec53021_3611_1_513 (nat_lit 1)

theorem ec53021_3611_1_531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_480 P r) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_30 P C i) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_480 P r) (ec53021_3611_1_30 P C i))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_480 P r) → @LT.lt.{0} Real Real.instLT (ec53021_3611_1_30 P C i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_480 P r) (ec53021_3611_1_30 P C i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3611_1_480 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_30 P C i) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_480 P r) (ec53021_3611_1_30 P C i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec53021_3611_1_480 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec53021_3611_1_30 P C i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_480 P r) (ec53021_3611_1_30 P C i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_480 P r) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_30 P C i) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_480 P r) (ec53021_3611_1_30 P C i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_480 P r) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_30 P C i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_480 P r) (ec53021_3611_1_30 P C i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3611_1_480 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_30 P C i) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_480 P r) (ec53021_3611_1_30 P C i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec53021_3611_1_480 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_30 P C i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_480 P r) (ec53021_3611_1_30 P C i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_480 P r) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_480 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_480 P r) (ec53021_3611_1_30 P C i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec53021_3611_1_30 P C i) → @LE.le.{0} Real Real.instLE (ec53021_3611_1_30 P C i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_480 P r) (ec53021_3611_1_30 P C i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_480 P r) (ec53021_3611_1_30 P C i)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_480 P r) (ec53021_3611_1_30 P C i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_480 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_30 P C i)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_480 P r) (ec53021_3611_1_30 P C i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_480 P r) (ec53021_3611_1_30 P C i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_480 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_30 P C i)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53021_3611_1_480 P r) (ec53021_3611_1_30 P C i)

@[reducible] noncomputable def ec53021_3611_1_536 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3611_1_521

@[reducible] noncomputable def ec53021_3611_1_538 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_3611_1_516

@[reducible] noncomputable def ec53021_3611_1_539 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53021_3611_1_524

@[reducible] noncomputable def ec53021_3611_1_540 :
    Nat :=
  ec53021_3611_1_412 ec53021_3611_1_264

@[reducible] noncomputable def ec53021_3611_1_542 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_21

theorem ec53021_3611_1_544 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3611_1_144 ec53021_3611_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53021_3611_1_144 ec53021_3611_1_455) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_144 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec53021_3611_1_144 ec53021_3611_1_455

theorem ec53021_3611_1_546 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3611_1_144 ec53021_3611_1_455 ec53021_3611_1_144 ec53021_3611_1_455 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec53021_3611_1_144 ec53021_3611_1_455

theorem ec53021_3611_1_547 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3611_1_144 ec53021_3611_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53021_3611_1_144 ec53021_3611_1_455) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_144 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec53021_3611_1_144 ec53021_3611_1_455

theorem ec53021_3611_1_548 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3611_1_144 ec53021_3611_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3611_1_144 ec53021_3611_1_455 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec53021_3611_1_144 ec53021_3611_1_455

@[reducible] noncomputable def ec53021_3611_1_549 :
    Nat :=
  Nat.mul (nat_lit 70) ec53021_3611_1_521

@[reducible] noncomputable def ec53021_3611_1_550 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_21

theorem ec53021_3611_1_552 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_545 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_545 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53021_3611_1_545

theorem ec53021_3611_1_553 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_545 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_545 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_3611_1_545

theorem ec53021_3611_1_554 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3611_1_545 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3611_1_545 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3611_1_545 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_3611_1_545

theorem ec53021_3611_1_555 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_545 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_545 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3611_1_545 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_3611_1_545

theorem ec53021_3611_1_557 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3611_1_545 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3611_1_545 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_3611_1_545

theorem ec53021_3611_1_558 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53021_3611_1_85 ec53021_3611_1_492 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53021_3611_1_85 ec53021_3611_1_492) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_85 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec53021_3611_1_85 ec53021_3611_1_492

@[reducible] noncomputable def ec53021_3611_1_560 :
    Nat :=
  ec53021_3611_1_412 ec53021_3611_1_280

theorem ec53021_3611_1_561 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53021_3611_1_94 ec53021_3611_1_490 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53021_3611_1_94 ec53021_3611_1_490) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_94 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec53021_3611_1_94 ec53021_3611_1_490

theorem ec53021_3611_1_562 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53021_3611_1_85 ec53021_3611_1_492 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53021_3611_1_85 ec53021_3611_1_492 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec53021_3611_1_85 ec53021_3611_1_492

theorem ec53021_3611_1_564 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53021_3611_1_94 ec53021_3611_1_490 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53021_3611_1_94 ec53021_3611_1_490 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec53021_3611_1_94 ec53021_3611_1_490

theorem ec53021_3611_1_565 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53021_3611_1_85 ec53021_3611_1_492 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53021_3611_1_85 ec53021_3611_1_492) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_85 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec53021_3611_1_85 ec53021_3611_1_492

@[reducible] noncomputable def ec53021_3611_1_566 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_65

theorem ec53021_3611_1_567 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53021_3611_1_94 ec53021_3611_1_490 ec53021_3611_1_94 ec53021_3611_1_490 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec53021_3611_1_94 ec53021_3611_1_490

@[reducible] noncomputable def ec53021_3611_1_568 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3611_1_542

theorem ec53021_3611_1_571 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53021_3611_1_94 ec53021_3611_1_490 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53021_3611_1_94 ec53021_3611_1_490) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_94 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec53021_3611_1_94 ec53021_3611_1_490

theorem ec53021_3611_1_574 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53021_3611_1_85 ec53021_3611_1_492 ec53021_3611_1_85 ec53021_3611_1_492 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec53021_3611_1_85 ec53021_3611_1_492

@[reducible] noncomputable def ec53021_3611_1_575 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_65

theorem ec53021_3611_1_576 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_572 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_572 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53021_3611_1_572

theorem ec53021_3611_1_577 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_569 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_569 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53021_3611_1_569

@[reducible] noncomputable def ec53021_3611_1_578 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 88544371553805847756729)) ec53021_3611_1_536

theorem ec53021_3611_1_579 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3611_1_569 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3611_1_569 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_3611_1_569

theorem ec53021_3611_1_580 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_569 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_569 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_3611_1_569

theorem ec53021_3611_1_581 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_572 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_572 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_3611_1_572

@[reducible] noncomputable def ec53021_3611_1_585 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_106

@[reducible] noncomputable def ec53021_3611_1_586 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_106

@[reducible] noncomputable def ec53021_3611_1_588 :
    Nat :=
  ec53021_3611_1_412 ec53021_3611_1_290

@[reducible] noncomputable def ec53021_3611_1_598 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_155

@[reducible] noncomputable def ec53021_3611_1_600 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_155

@[reducible] noncomputable def ec53021_3611_1_601 :
    Nat :=
  ec53021_3611_1_412 ec53021_3611_1_304

theorem ec53021_3611_1_602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3611_1_67 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3611_1_117 (ec53021_3611_1_67 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53021_3611_1_117 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec53021_3611_1_117 ec53021_3611_1_69 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53021_3611_1_44))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec53021_3611_1_44 (ec53021_3611_1_24 P C) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q_pos P C)).1

@[reducible] noncomputable def ec53021_3611_1_603 :
    Nat :=
  ec53021_3611_1_412 ec53021_3611_1_316

theorem ec53021_3611_1_604 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 ec53021_3611_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3611_1_100 ec53021_3611_1_533) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_100 d) :=
  ec53021_3611_1_158 ec53021_3611_1_533

@[reducible] noncomputable def ec53021_3611_1_606 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_173

@[reducible] noncomputable def ec53021_3611_1_607 :
    Nat :=
  Nat.mul (nat_lit 16) ec53021_3611_1_598

@[reducible] noncomputable def ec53021_3611_1_608 :
    Nat :=
  Nat.mul (nat_lit 220) ec53021_3611_1_598

@[reducible] noncomputable def ec53021_3611_1_609 :
    Nat :=
  Nat.mul (nat_lit 300) ec53021_3611_1_600

theorem ec53021_3611_1_610 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 ec53021_3611_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec53021_3611_1_100 ec53021_3611_1_533) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_100 d) :=
  ec53021_3611_1_141 ec53021_3611_1_533

theorem ec53021_3611_1_611 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 ec53021_3611_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 ec53021_3611_1_533 d t :=
  ec53021_3611_1_148 ec53021_3611_1_533

theorem ec53021_3611_1_612 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 ec53021_3611_1_533 ec53021_3611_1_100 ec53021_3611_1_533 :=
  ec53021_3611_1_150 ec53021_3611_1_533

@[reducible] noncomputable def ec53021_3611_1_613 :
    Nat :=
  Nat.mul (nat_lit 300) ec53021_3611_1_601

@[reducible] noncomputable def ec53021_3611_1_615 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_173

theorem ec53021_3611_1_617 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_616 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_616 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_3611_1_616

theorem ec53021_3611_1_618 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_616 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_616 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53021_3611_1_616

@[reducible] noncomputable def ec53021_3611_1_619 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_210

@[reducible] noncomputable def ec53021_3611_1_620 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_210

@[reducible] noncomputable def ec53021_3611_1_621 :
    Nat :=
  ec53021_3611_1_412 ec53021_3611_1_335

theorem ec53021_3611_1_623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (ec53021_3611_1_339 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53021_3611_1_339 P)).1 (ec53021_3611_1_27 P).2

@[reducible] noncomputable def ec53021_3611_1_629 :
    Nat → Nat :=
  Nat.add ec53021_3611_1_621

@[reducible] noncomputable def ec53021_3611_1_630 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_244

@[reducible] noncomputable def ec53021_3611_1_631 :
    Nat :=
  ec53021_3611_1_412 ec53021_3611_1_345

@[reducible] noncomputable def ec53021_3611_1_635 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_244

@[reducible] noncomputable def ec53021_3611_1_637 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_268

@[reducible] noncomputable def ec53021_3611_1_640 :
    Nat :=
  ec53021_3611_1_412 ec53021_3611_1_364

@[reducible] noncomputable def ec53021_3611_1_641 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_268

@[reducible] noncomputable def ec53021_3611_1_642 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_277

@[reducible] noncomputable def ec53021_3611_1_644 :
    Nat :=
  ec53021_3611_1_412 ec53021_3611_1_376

@[reducible] noncomputable def ec53021_3611_1_645 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_277

theorem ec53021_3611_1_646 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_545 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3611_1_69) ec53021_3611_1_189 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53021_3611_1_545 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53021_3611_1_69)) (Nat.mul n ec53021_3611_1_189) :=
  ec53021_3611_1_553 ec53021_3611_1_69 ec53021_3611_1_189

@[reducible] noncomputable def ec53021_3611_1_647 :
    Nat :=
  ec53021_3611_1_412 ec53021_3611_1_391

@[reducible] noncomputable def ec53021_3611_1_649 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_291

@[reducible] noncomputable def ec53021_3611_1_650 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_3611_1_644

@[reducible] noncomputable def ec53021_3611_1_651 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_291

@[reducible] noncomputable def ec53021_3611_1_652 :
    Nat → Nat :=
  Nat.add ec53021_3611_1_650

@[reducible] noncomputable def ec53021_3611_1_654 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_303

@[reducible] noncomputable def ec53021_3611_1_656 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_303

@[reducible] noncomputable def ec53021_3611_1_657 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_320

@[reducible] noncomputable def ec53021_3611_1_658 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_320

@[reducible] noncomputable def ec53021_3611_1_661 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_329

@[reducible] noncomputable def ec53021_3611_1_662 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_329

@[reducible] noncomputable def ec53021_3611_1_663 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_349

@[reducible] noncomputable def ec53021_3611_1_664 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_349

@[reducible] noncomputable def ec53021_3611_1_666 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_361

@[reducible] noncomputable def ec53021_3611_1_668 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_361

@[reducible] noncomputable def ec53021_3611_1_669 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_383

@[reducible] noncomputable def ec53021_3611_1_670 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_383

@[reducible] noncomputable def ec53021_3611_1_673 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_395

@[reducible] noncomputable def ec53021_3611_1_674 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_395

@[reducible] noncomputable def ec53021_3611_1_675 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_408

@[reducible] noncomputable def ec53021_3611_1_677 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_408

@[reducible] noncomputable def ec53021_3611_1_678 :
    Nat :=
  Nat.add ec53021_3611_1_399 ec53021_3611_1_514

@[reducible] noncomputable def ec53021_3611_1_682 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_415

@[reducible] noncomputable def ec53021_3611_1_683 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_415

@[reducible] noncomputable def ec53021_3611_1_688 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_428

@[reducible] noncomputable def ec53021_3611_1_689 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_428

@[reducible] noncomputable def ec53021_3611_1_690 :
    Nat :=
  Nat.add ec53021_3611_1_447 ec53021_3611_1_500

@[reducible] noncomputable def ec53021_3611_1_699 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_446

@[reducible] noncomputable def ec53021_3611_1_700 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_446

@[reducible] noncomputable def ec53021_3611_1_706 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_473

@[reducible] noncomputable def ec53021_3611_1_707 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_473

@[reducible] noncomputable def ec53021_3611_1_710 :
    Nat :=
  ec53021_3611_1_513 ec53021_3611_1_484

@[reducible] noncomputable def ec53021_3611_1_711 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_484

@[reducible] noncomputable def ec53021_3611_1_713 :
    Nat :=
  ec53021_3611_1_515 ec53021_3611_1_503

theorem ec53021_3611_1_726 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53021_3611_1_91 ec53021_3611_1_366 ec53021_3611_1_51 ec53021_3611_1_289 :=
  ec53021_3611_1_423 ec53021_3611_1_51 ec53021_3611_1_42 ec53021_3611_1_289 ec53021_3611_1_419

@[reducible] noncomputable def ec53021_3611_1_735 :
    Nat :=
  Nat.add ec53021_3611_1_568 ec53021_3611_1_549

@[reducible] noncomputable def ec53021_3611_1_736 :
    Nat :=
  Nat.add ec53021_3611_1_539 ec53021_3611_1_586

@[reducible] noncomputable def ec53021_3611_1_739 :
    Nat :=
  ec53021_3611_1_25 ec53021_3611_1_736

@[reducible] noncomputable def ec53021_3611_1_742 :
    Nat :=
  Nat.add ec53021_3611_1_560 ec53021_3611_1_603

@[reducible] noncomputable def ec53021_3611_1_744 :
    Nat :=
  Nat.add ec53021_3611_1_585 ec53021_3611_1_598

@[reducible] noncomputable def ec53021_3611_1_748 :
    Nat :=
  ec53021_3611_1_25 ec53021_3611_1_744

@[reducible] noncomputable def ec53021_3611_1_749 :
    Nat :=
  ec53021_3611_1_23 ec53021_3611_1_742

@[reducible] noncomputable def ec53021_3611_1_750 :
    Nat :=
  ec53021_3611_1_652 ec53021_3611_1_508

@[reducible] noncomputable def ec53021_3611_1_752 :
    Nat :=
  Nat.add ec53021_3611_1_606 ec53021_3611_1_607

@[reducible] noncomputable def ec53021_3611_1_754 :
    Nat :=
  ec53021_3611_1_5 ec53021_3611_1_752

theorem ec53021_3611_1_757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_371 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3611_1_398 P).1 (ec53021_3611_1_369 P).1 (ec53021_3611_1_623 P)

theorem ec53021_3611_1_758 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec53021_3611_1_59 ec53021_3611_1_437 ec53021_3611_1_2 ec53021_3611_1_193 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec53021_3611_1_59 ec53021_3611_1_437 ec53021_3611_1_2 ec53021_3611_1_314 ec53021_3611_1_193 ec53021_3611_1_494

theorem ec53021_3611_1_759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_370 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3611_1_402 P).1 (ec53021_3611_1_374 P).1 (ec53021_3611_1_623 P)

@[reducible] noncomputable def ec53021_3611_1_760 :
    Nat :=
  ec53021_3611_1_629 ec53021_3611_1_640

@[reducible] noncomputable def ec53021_3611_1_761 :
    Nat :=
  Nat.add ec53021_3611_1_630 ec53021_3611_1_637

@[reducible] noncomputable def ec53021_3611_1_771 :
    Nat :=
  Nat.add ec53021_3611_1_649 ec53021_3611_1_654

theorem ec53021_3611_1_772 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec53021_3611_1_48 (ec53021_3611_1_476 P) ec53021_3611_1_1 (ec53021_3611_1_165 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 260) ec53021_3611_1_48 (ec53021_3611_1_476 P) ec53021_3611_1_1 (ec53021_3611_1_363 P) (ec53021_3611_1_165 P) (ec53021_3611_1_523 P)

@[reducible] noncomputable def ec53021_3611_1_773 :
    Nat :=
  Nat.add ec53021_3611_1_673 ec53021_3611_1_615

theorem ec53021_3611_1_775 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3611_1_144 ec53021_3611_1_455 ec53021_3611_1_88 ec53021_3611_1_367 :=
  ec53021_3611_1_548 ec53021_3611_1_88 ec53021_3611_1_42 ec53021_3611_1_367 ec53021_3611_1_546

@[reducible] noncomputable def ec53021_3611_1_776 :
    Nat :=
  Nat.add ec53021_3611_1_645 ec53021_3611_1_663

@[reducible] noncomputable def ec53021_3611_1_777 :
    Nat :=
  Nat.add ec53021_3611_1_677 ec53021_3611_1_609

@[reducible] noncomputable def ec53021_3611_1_778 :
    Nat :=
  Nat.add ec53021_3611_1_700 ec53021_3611_1_575

@[reducible] noncomputable def ec53021_3611_1_779 :
    Nat :=
  ec53021_3611_1_5 ec53021_3611_1_773

@[reducible] noncomputable def ec53021_3611_1_780 :
    Nat :=
  Nat.add ec53021_3611_1_710 ec53021_3611_1_550

@[reducible] noncomputable def ec53021_3611_1_782 :
    Nat :=
  ec53021_3611_1_5 ec53021_3611_1_776

@[reducible] noncomputable def ec53021_3611_1_783 :
    Nat :=
  ec53021_3611_1_5 ec53021_3611_1_777

@[reducible] noncomputable def ec53021_3611_1_784 :
    Nat :=
  ec53021_3611_1_5 ec53021_3611_1_778

@[reducible] noncomputable def ec53021_3611_1_785 :
    Nat :=
  Nat.add ec53021_3611_1_635 ec53021_3611_1_675

@[reducible] noncomputable def ec53021_3611_1_786 :
    Nat :=
  ec53021_3611_1_5 ec53021_3611_1_780

theorem ec53021_3611_1_787 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53021_3611_1_94 ec53021_3611_1_490 ec53021_3611_1_58 ec53021_3611_1_406 :=
  ec53021_3611_1_564 ec53021_3611_1_58 ec53021_3611_1_43 ec53021_3611_1_406 ec53021_3611_1_567

theorem ec53021_3611_1_789 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53021_3611_1_85 ec53021_3611_1_492 ec53021_3611_1_62 ec53021_3611_1_285 :=
  ec53021_3611_1_562 ec53021_3611_1_62 ec53021_3611_1_292 ec53021_3611_1_285 ec53021_3611_1_574

@[reducible] noncomputable def ec53021_3611_1_791 :
    Nat :=
  ec53021_3611_1_5 ec53021_3611_1_785

@[reducible] noncomputable def ec53021_3611_1_792 :
    Nat :=
  Nat.add ec53021_3611_1_662 ec53021_3611_1_664

@[reducible] noncomputable def ec53021_3611_1_793 :
    Nat :=
  Nat.add ec53021_3611_1_608 ec53021_3611_1_707

@[reducible] noncomputable def ec53021_3611_1_794 :
    Nat :=
  Nat.add ec53021_3611_1_682 ec53021_3611_1_641

@[reducible] noncomputable def ec53021_3611_1_795 :
    Nat :=
  Nat.add ec53021_3611_1_657 ec53021_3611_1_668

@[reducible] noncomputable def ec53021_3611_1_796 :
    Nat :=
  ec53021_3611_1_5 ec53021_3611_1_795

@[reducible] noncomputable def ec53021_3611_1_797 :
    Nat :=
  ec53021_3611_1_5 ec53021_3611_1_793

@[reducible] noncomputable def ec53021_3611_1_798 :
    Nat :=
  Nat.add ec53021_3611_1_620 ec53021_3611_1_711

theorem ec53021_3611_1_801 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec53021_3611_1_91 ec53021_3611_1_366 ec53021_3611_1_13 ec53021_3611_1_190 :=
  ec53021_3611_1_423 ec53021_3611_1_13 ec53021_3611_1_39 ec53021_3611_1_190 ec53021_3611_1_726

@[reducible] noncomputable def ec53021_3611_1_804 :
    Nat :=
  Nat.add ec53021_3611_1_656 ec53021_3611_1_699

@[reducible] noncomputable def ec53021_3611_1_805 :
    Nat :=
  Nat.add ec53021_3611_1_735 ec53021_3611_1_578

@[reducible] noncomputable def ec53021_3611_1_806 :
    Nat :=
  Nat.add ec53021_3611_1_689 ec53021_3611_1_661

@[reducible] noncomputable def ec53021_3611_1_807 :
    Nat :=
  Nat.add ec53021_3611_1_670 ec53021_3611_1_674

@[reducible] noncomputable def ec53021_3611_1_810 :
    Nat :=
  ec53021_3611_1_5 ec53021_3611_1_806

theorem ec53021_3611_1_812 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 ec53021_3611_1_533 ec53021_3611_1_47 ec53021_3611_1_448 :=
  ec53021_3611_1_611 ec53021_3611_1_47 ec53021_3611_1_37 ec53021_3611_1_448 ec53021_3611_1_612

theorem ec53021_3611_1_817 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3611_1_9 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3611_1_434 P) (ec53021_3611_1_9 P r) (ec53021_3611_1_759 P) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.pad_lo P r)

@[reducible] noncomputable def ec53021_3611_1_822 :
    Nat :=
  Nat.add ec53021_3611_1_706 ec53021_3611_1_683

@[reducible] noncomputable def ec53021_3611_1_824 :
    Nat :=
  ec53021_3611_1_5 ec53021_3611_1_822

@[reducible] noncomputable def ec53021_3611_1_826 :
    Nat :=
  Nat.add ec53021_3611_1_713 ec53021_3611_1_688

@[reducible] noncomputable def ec53021_3611_1_828 :
    Nat :=
  ec53021_3611_1_5 ec53021_3611_1_826

@[reducible] noncomputable def ec53021_3611_1_833 :
    Nat :=
  Nat.add ec53021_3611_1_619 ec53021_3611_1_761

@[reducible] noncomputable def ec53021_3611_1_834 :
    Nat :=
  ec53021_3611_1_5 ec53021_3611_1_833

@[reducible] noncomputable def ec53021_3611_1_839 :
    Nat :=
  Nat.add ec53021_3611_1_771 ec53021_3611_1_642

@[reducible] noncomputable def ec53021_3611_1_840 :
    Nat :=
  Nat.add ec53021_3611_1_566 ec53021_3611_1_798

@[reducible] noncomputable def ec53021_3611_1_841 :
    Nat :=
  ec53021_3611_1_5 ec53021_3611_1_839

@[reducible] noncomputable def ec53021_3611_1_842 :
    Nat :=
  ec53021_3611_1_5 ec53021_3611_1_840

theorem ec53021_3611_1_844 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53021_3611_1_85 ec53021_3611_1_492 ec53021_3611_1_17 ec53021_3611_1_194 :=
  ec53021_3611_1_562 ec53021_3611_1_17 ec53021_3611_1_39 ec53021_3611_1_194 ec53021_3611_1_789

@[reducible] noncomputable def ec53021_3611_1_845 :
    Nat :=
  Nat.add ec53021_3611_1_794 ec53021_3611_1_651

theorem ec53021_3611_1_846 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3611_1_144 ec53021_3611_1_455 ec53021_3611_1_49 ec53021_3611_1_288 :=
  ec53021_3611_1_548 ec53021_3611_1_49 ec53021_3611_1_43 ec53021_3611_1_288 ec53021_3611_1_775

@[reducible] noncomputable def ec53021_3611_1_847 :
    Nat :=
  ec53021_3611_1_5 ec53021_3611_1_845

@[reducible] noncomputable def ec53021_3611_1_848 :
    Nat :=
  Nat.add ec53021_3611_1_792 ec53021_3611_1_658

@[reducible] noncomputable def ec53021_3611_1_851 :
    Nat :=
  ec53021_3611_1_5 ec53021_3611_1_848

theorem ec53021_3611_1_853 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_440 P) (ec53021_3611_1_67 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ (ec53021_3611_1_501 P C).1 (ec53021_3611_1_757 P) (ec53021_3611_1_602 P C)

@[reducible] noncomputable def ec53021_3611_1_854 :
    Nat :=
  Nat.add ec53021_3611_1_739 ec53021_3611_1_754

theorem ec53021_3611_1_855 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53021_3611_1_94 ec53021_3611_1_490 ec53021_3611_1_10 ec53021_3611_1_203 :=
  ec53021_3611_1_564 ec53021_3611_1_10 ec53021_3611_1_292 ec53021_3611_1_203 ec53021_3611_1_787

theorem ec53021_3611_1_856 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_67 P C) (ec53021_3611_1_9 P r)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ (ec53021_3611_1_172 P r C).1 (ec53021_3611_1_602 P C) (ec53021_3611_1_817 P r)

@[reducible] noncomputable def ec53021_3611_1_857 :
    Nat :=
  Nat.add ec53021_3611_1_669 ec53021_3611_1_804

@[reducible] noncomputable def ec53021_3611_1_858 :
    Nat :=
  Nat.add ec53021_3611_1_666 ec53021_3611_1_807

@[reducible] noncomputable def ec53021_3611_1_860 :
    Nat :=
  ec53021_3611_1_5 ec53021_3611_1_858

@[reducible] noncomputable def ec53021_3611_1_861 :
    Nat :=
  ec53021_3611_1_5 ec53021_3611_1_857

theorem ec53021_3611_1_866 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3611_1_100 ec53021_3611_1_533 ec53021_3611_1_14 ec53021_3611_1_372 :=
  ec53021_3611_1_611 ec53021_3611_1_14 ec53021_3611_1_69 ec53021_3611_1_372 ec53021_3611_1_812

theorem ec53021_3611_1_873 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec53021_3611_1_144 ec53021_3611_1_455 ec53021_3611_1_20 ec53021_3611_1_177 :=
  ec53021_3611_1_548 ec53021_3611_1_20 ec53021_3611_1_37 ec53021_3611_1_177 ec53021_3611_1_846

@[reducible] noncomputable def ec53021_3611_1_877 :
    Nat :=
  Nat.add ec53021_3611_1_791 ec53021_3611_1_810

@[reducible] noncomputable def ec53021_3611_1_879 :
    Nat :=
  Nat.add ec53021_3611_1_783 ec53021_3611_1_824

@[reducible] noncomputable def ec53021_3611_1_881 :
    Nat :=
  Nat.add ec53021_3611_1_786 ec53021_3611_1_828

theorem ec53021_3611_1_884 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53021_3611_1_144 ec53021_3611_1_455) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3611_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_144 (nat_lit 1)) :=
  ec53021_3611_1_547 (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec53021_3611_1_873

@[reducible] noncomputable def ec53021_3611_1_887 :
    Nat :=
  Nat.add ec53021_3611_1_782 ec53021_3611_1_841

@[reducible] noncomputable def ec53021_3611_1_890 :
    Nat :=
  Nat.add ec53021_3611_1_851 ec53021_3611_1_796

theorem ec53021_3611_1_892 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec53021_3611_1_480 P r) (ec53021_3611_1_30 P C i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ (ec53021_3611_1_531 P r C i).1 (ec53021_3611_1_487 P r).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3611_1_535 P C) (ec53021_3611_1_30 P C i) (ec53021_3611_1_853 P C) (ec53021_3611_1_36 P C i))

@[reducible] noncomputable def ec53021_3611_1_913 :
    Nat :=
  Nat.add ec53021_3611_1_748 ec53021_3611_1_877

@[reducible] noncomputable def ec53021_3611_1_914 :
    Nat :=
  Nat.add ec53021_3611_1_847 ec53021_3611_1_842

@[reducible] noncomputable def ec53021_3611_1_918 :
    Nat :=
  Nat.add ec53021_3611_1_779 ec53021_3611_1_879

@[reducible] noncomputable def ec53021_3611_1_920 :
    Nat :=
  Nat.add ec53021_3611_1_860 ec53021_3611_1_854

@[reducible] noncomputable def ec53021_3611_1_921 :
    Nat :=
  Nat.add ec53021_3611_1_797 ec53021_3611_1_881

@[reducible] noncomputable def ec53021_3611_1_923 :
    Nat :=
  Nat.add ec53021_3611_1_784 ec53021_3611_1_887

@[reducible] noncomputable def ec53021_3611_1_930 :
    Nat :=
  Nat.add ec53021_3611_1_805 ec53021_3611_1_913

@[reducible] noncomputable def ec53021_3611_1_933 :
    Nat :=
  Nat.add ec53021_3611_1_861 ec53021_3611_1_890

@[reducible] noncomputable def ec53021_3611_1_934 :
    Nat :=
  Nat.add ec53021_3611_1_834 ec53021_3611_1_914

theorem ec53021_3611_1_936 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119073876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119073876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119073876) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_405 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)

theorem ec53021_3611_1_938 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119073876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119073876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119073876) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)

theorem ec53021_3611_1_939 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) ec53021_3611_1_405 (ec53021_3611_1_932 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)

theorem ec53021_3611_1_940 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119073876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119073876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119073876) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_405 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)

theorem ec53021_3611_1_941 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_3611_1_937 P r)

theorem ec53021_3611_1_942 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3611_1_937 P r)

theorem ec53021_3611_1_943 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3611_1_937 P r)

theorem ec53021_3611_1_944 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3611_1_937 P r)

theorem ec53021_3611_1_945 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3611_1_937 P r)

theorem ec53021_3611_1_946 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3611_1_937 P r)

theorem ec53021_3611_1_947 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_3611_1_937 P r)

theorem ec53021_3611_1_948 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_3611_1_937 P r)

theorem ec53021_3611_1_949 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3611_1_937 P r)

theorem ec53021_3611_1_950 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_3611_1_937 P r)

theorem ec53021_3611_1_954 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3611_1_292) ec53021_3611_1_486 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53021_3611_1_292)) (Nat.mul n ec53021_3611_1_486) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_945 P r ec53021_3611_1_292 ec53021_3611_1_486

@[reducible] noncomputable def ec53021_3611_1_961 :
    Nat :=
  Nat.add ec53021_3611_1_918 ec53021_3611_1_921

@[reducible] noncomputable def ec53021_3611_1_964 :
    Nat :=
  Nat.add ec53021_3611_1_933 ec53021_3611_1_920

@[reducible] noncomputable def ec53021_3611_1_966 :
    Nat :=
  Nat.add ec53021_3611_1_934 ec53021_3611_1_923

theorem ec53021_3611_1_970 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3611_1_314 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec53021_3611_1_59 ec53021_3611_1_437 (Nat.add ec53021_3611_1_205 ec53021_3611_1_279) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3611_1_314 (nat_lit 0) (ec53021_3611_1_75 ec53021_3611_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53021_3611_1_493) (ec53021_3611_1_491 ec53021_3611_1_2 ec53021_3611_1_314 ec53021_3611_1_193 ec53021_3611_1_494) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_3611_1_493 ec53021_3611_1_205 ec53021_3611_1_279 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_3611_1_493 ec53021_3611_1_140 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_3611_1_493 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3611_1_69 (nat_lit 0) ec53021_3611_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53021_3611_1_493) (ec53021_3611_1_495 (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53021_3611_1_758) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_3611_1_493 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec53021_3611_1_69) ec53021_3611_1_314 ec53021_3611_1_143 ec53021_3611_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53021_3611_1_493 ec53021_3611_1_69 ec53021_3611_1_93 (nat_lit 1000000) (ec53021_3611_1_491 (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec53021_3611_1_758)) (ec53021_3611_1_495 ec53021_3611_1_2 ec53021_3611_1_314 ec53021_3611_1_193 ec53021_3611_1_494) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53021_3611_1_314 ec53021_3611_1_69 Bool.false (nat_lit 1000000) (nat_lit 0) ec53021_3611_1_310)))

theorem ec53021_3611_1_972 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3611_1_45 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3611_1_314 (ec53021_3611_1_45 P) ec53021_3611_1_970 (ec53021_3611_1_336 P)

theorem ec53021_3611_1_973 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53021_3611_1_314) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_45 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec53021_3611_1_314 (ec53021_3611_1_45 P) (ec53021_3611_1_336 P) ec53021_3611_1_970

theorem ec53021_3611_1_974 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_45 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_16 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53021_3611_1_45 P) (ec53021_3611_1_16 P) (ec53021_3611_1_4 P) (ec53021_3611_1_972 P)

theorem ec53021_3611_1_975 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3611_1_16 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3611_1_45 P) (ec53021_3611_1_16 P) (ec53021_3611_1_972 P) (ec53021_3611_1_4 P)

theorem ec53021_3611_1_976 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3611_1_16 P) ec53021_3611_1_60) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3611_1_239 P).1 (ec53021_3611_1_975 P)

theorem ec53021_3611_1_977 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec53021_3611_1_16 P) ec53021_3611_1_50) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec53021_3611_1_238 P).1 (ec53021_3611_1_975 P)

theorem ec53021_3611_1_979 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 354177486215223391175200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 354177486215223391175200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 354177486215223391175200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)

theorem ec53021_3611_1_980 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 354177486215223391175200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 354177486215223391175200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 354177486215223391175200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)

theorem ec53021_3611_1_981 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 354177486215223391175200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 354177486215223391175200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 354177486215223391175200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)

theorem ec53021_3611_1_982 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)

theorem ec53021_3611_1_983 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3611_1_978 P r C i)

theorem ec53021_3611_1_984 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3611_1_978 P r C i)

theorem ec53021_3611_1_987 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_3611_1_978 P r C i)

theorem ec53021_3611_1_988 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3611_1_978 P r C i)

theorem ec53021_3611_1_989 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_3611_1_978 P r C i)

theorem ec53021_3611_1_990 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3611_1_978 P r C i)

theorem ec53021_3611_1_992 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_3611_1_978 P r C i)

theorem ec53021_3611_1_993 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3611_1_978 P r C i)

theorem ec53021_3611_1_994 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_286 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53021_3611_1_286 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec53021_3611_1_29 P) (ec53021_3611_1_976 P)

theorem ec53021_3611_1_996 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3611_1_6 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53021_3611_1_287 P) (ec53021_3611_1_6 P r) (ec53021_3611_1_977 P) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.hub_lo P r)

theorem ec53021_3611_1_997 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec53021_3611_1_598 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul n ec53021_3611_1_598) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_993 P r C i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec53021_3611_1_598

theorem ec53021_3611_1_998 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_6 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_477 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec53021_3611_1_6 P r) (ec53021_3611_1_477 P) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.hub_hi P r) (ec53021_3611_1_996 P r)

theorem ec53021_3611_1_1000 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_477 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53021_3611_1_287 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec53021_3611_1_477 P) (ec53021_3611_1_287 P) Bool.false (nat_lit 2) (nat_lit 1) (ec53021_3611_1_284 (ec53021_3611_1_287 P) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))) (@Eq.refl.{1} Bool Bool.true)).1 (ec53021_3611_1_977 P)

@[reducible] noncomputable def ec53021_3611_1_1001 :
    Nat :=
  Nat.add ec53021_3611_1_930 ec53021_3611_1_961

theorem ec53021_3611_1_1002 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) ec53021_3611_1_391 (ec53021_3611_1_926 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_938 P r ec53021_3611_1_391 (ec53021_3611_1_475 P r) (ec53021_3611_1_926 P r) (ec53021_3611_1_939 P r)

@[reducible] noncomputable def ec53021_3611_1_1004 :
    Nat :=
  Nat.add ec53021_3611_1_966 ec53021_3611_1_964

theorem ec53021_3611_1_1006 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) ec53021_3611_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_405 ec53021_3611_1_376) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_940 P r ec53021_3611_1_376 ec53021_3611_1_43 (ec53021_3611_1_924 P r) (ec53021_3611_1_1002 P r)

theorem ec53021_3611_1_1007 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) ec53021_3611_1_376 (ec53021_3611_1_924 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_938 P r ec53021_3611_1_376 ec53021_3611_1_43 (ec53021_3611_1_924 P r) (ec53021_3611_1_1002 P r)

theorem ec53021_3611_1_1010 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_3611_1_43)) (Nat.mul (nat_lit 6) ec53021_3611_1_644) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_945 P r ec53021_3611_1_43 ec53021_3611_1_644 (nat_lit 6) (ec53021_3611_1_936 P r ec53021_3611_1_376 ec53021_3611_1_43 (ec53021_3611_1_924 P r) (ec53021_3611_1_1002 P r))

theorem ec53021_3611_1_1011 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_503 (ec53021_3611_1_967 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_503 (ec53021_3611_1_460 P r) (ec53021_3611_1_967 P r C i) (ec53021_3611_1_982 P r C i)

theorem ec53021_3611_1_1013 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) ec53021_3611_1_364 (ec53021_3611_1_919 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_938 P r ec53021_3611_1_364 ec53021_3611_1_33 (ec53021_3611_1_919 P r) (ec53021_3611_1_1007 P r)

theorem ec53021_3611_1_1016 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) ec53021_3611_1_345 (ec53021_3611_1_912 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_938 P r ec53021_3611_1_345 (ec53021_3611_1_296 P) (ec53021_3611_1_912 P r) (ec53021_3611_1_1013 P r)

theorem ec53021_3611_1_1018 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_484 (ec53021_3611_1_965 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_484 ec53021_3611_1_43 (ec53021_3611_1_965 P r C i) (ec53021_3611_1_1011 P r C i)

theorem ec53021_3611_1_1020 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) ec53021_3611_1_335 (ec53021_3611_1_894 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_938 P r ec53021_3611_1_335 (ec53021_3611_1_102 P) (ec53021_3611_1_894 P r) (ec53021_3611_1_1016 P r)

theorem ec53021_3611_1_1021 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_102 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_405 ec53021_3611_1_335) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_936 P r ec53021_3611_1_335 (ec53021_3611_1_102 P) (ec53021_3611_1_894 P r) (ec53021_3611_1_1016 P r)

theorem ec53021_3611_1_1025 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) ec53021_3611_1_316 (ec53021_3611_1_880 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_938 P r ec53021_3611_1_316 (ec53021_3611_1_375 P) (ec53021_3611_1_880 P r) (ec53021_3611_1_1020 P r)

theorem ec53021_3611_1_1028 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) ec53021_3611_1_304 (ec53021_3611_1_875 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_938 P r ec53021_3611_1_304 (ec53021_3611_1_54 P) (ec53021_3611_1_875 P r) (ec53021_3611_1_1025 P r)

theorem ec53021_3611_1_1029 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) (ec53021_3611_1_54 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_405 ec53021_3611_1_304) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_940 P r ec53021_3611_1_304 (ec53021_3611_1_54 P) (ec53021_3611_1_875 P r) (ec53021_3611_1_1025 P r)

theorem ec53021_3611_1_1030 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_473 (ec53021_3611_1_963 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_473 (ec53021_3611_1_365 P) (ec53021_3611_1_963 P r C i) (ec53021_3611_1_1018 P r C i)

theorem ec53021_3611_1_1031 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3611_1_545 (Nat.add ec53021_3611_1_387 ec53021_3611_1_678) (Bool.or Bool.true Bool.true) :=
  ec53021_3611_1_554 ec53021_3611_1_387 ec53021_3611_1_678 Bool.true Bool.true (ec53021_3611_1_557 ec53021_3611_1_362 Bool.true (nat_lit 38399) (ec53021_3611_1_555 ec53021_3611_1_119 ec53021_3611_1_70 ec53021_3611_1_227 ec53021_3611_1_265 (ec53021_3611_1_646 (nat_lit 69) ec53021_3611_1_884) (ec53021_3611_1_552 ec53021_3611_1_43 ec53021_3611_1_249 (nat_lit 100) (ec53021_3611_1_544 ec53021_3611_1_49 ec53021_3611_1_43 ec53021_3611_1_288 ec53021_3611_1_775)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec53021_3611_1_94 ec53021_3611_1_490 (Nat.add ec53021_3611_1_315 ec53021_3611_1_337) ec53021_3611_1_119 ec53021_3611_1_70 (Nat.mul (nat_lit 69) ec53021_3611_1_130) (Nat.mul (nat_lit 100) ec53021_3611_1_219) (ec53021_3611_1_576 ec53021_3611_1_69 ec53021_3611_1_130 (nat_lit 69) (ec53021_3611_1_571 (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53021_3611_1_855)) (ec53021_3611_1_581 ec53021_3611_1_43 ec53021_3611_1_219 (nat_lit 100) (ec53021_3611_1_561 ec53021_3611_1_58 ec53021_3611_1_43 ec53021_3611_1_406 ec53021_3611_1_567)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_3611_1_572 ec53021_3611_1_315 ec53021_3611_1_337 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_3611_1_572 ec53021_3611_1_119 ec53021_3611_1_309 ec53021_3611_1_182 ec53021_3611_1_217 (ec53021_3611_1_581 ec53021_3611_1_69 ec53021_3611_1_151 (nat_lit 69) (ec53021_3611_1_561 (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53021_3611_1_855)) (ec53021_3611_1_576 ec53021_3611_1_292 ec53021_3611_1_191 (nat_lit 100) (ec53021_3611_1_571 ec53021_3611_1_10 ec53021_3611_1_292 ec53021_3611_1_203 ec53021_3611_1_787)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_3611_1_572 ec53021_3611_1_319 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_3611_1_572 ec53021_3611_1_292 ec53021_3611_1_43 ec53021_3611_1_168 ec53021_3611_1_209 (ec53021_3611_1_561 ec53021_3611_1_10 ec53021_3611_1_292 ec53021_3611_1_203 ec53021_3611_1_787) (ec53021_3611_1_571 ec53021_3611_1_58 ec53021_3611_1_43 ec53021_3611_1_406 ec53021_3611_1_567) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec53021_3611_1_554 ec53021_3611_1_399 ec53021_3611_1_514 Bool.true Bool.false (ec53021_3611_1_557 ec53021_3611_1_381 Bool.true (nat_lit 99) (ec53021_3611_1_555 ec53021_3611_1_123 ec53021_3611_1_80 ec53021_3611_1_237 ec53021_3611_1_282 (ec53021_3611_1_646 (nat_lit 61479) ec53021_3611_1_884) (ec53021_3611_1_552 ec53021_3611_1_42 ec53021_3611_1_269 (nat_lit 6400) (ec53021_3611_1_544 ec53021_3611_1_88 ec53021_3611_1_42 ec53021_3611_1_367 ec53021_3611_1_546)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec53021_3611_1_91 ec53021_3611_1_366 (Nat.add ec53021_3611_1_338 ec53021_3611_1_355) ec53021_3611_1_123 ec53021_3611_1_80 (Nat.mul (nat_lit 61479) ec53021_3611_1_137) (Nat.mul (nat_lit 6400) ec53021_3611_1_213) (ec53021_3611_1_429 ec53021_3611_1_69 ec53021_3611_1_137 (nat_lit 61479) (ec53021_3611_1_420 (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec53021_3611_1_801)) (ec53021_3611_1_435 ec53021_3611_1_42 ec53021_3611_1_213 (nat_lit 6400) (ec53021_3611_1_421 ec53021_3611_1_51 ec53021_3611_1_42 ec53021_3611_1_289 ec53021_3611_1_419)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_3611_1_422 ec53021_3611_1_338 ec53021_3611_1_355 Bool.true Bool.false (ec53021_3611_1_438 ec53021_3611_1_313 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_3611_1_422 ec53021_3611_1_118 ec53021_3611_1_73 ec53021_3611_1_176 ec53021_3611_1_223 (ec53021_3611_1_435 ec53021_3611_1_69 ec53021_3611_1_152 (nat_lit 20493) (ec53021_3611_1_421 (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec53021_3611_1_801)) (ec53021_3611_1_429 ec53021_3611_1_39 ec53021_3611_1_171 (nat_lit 12800) (ec53021_3611_1_420 ec53021_3611_1_13 ec53021_3611_1_39 ec53021_3611_1_190 ec53021_3611_1_726)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec53021_3611_1_85 ec53021_3611_1_492 (Nat.add ec53021_3611_1_354 ec53021_3611_1_368) ec53021_3611_1_118 ec53021_3611_1_73 (Nat.mul (nat_lit 20493) ec53021_3611_1_133) (Nat.mul (nat_lit 12800) ec53021_3611_1_179) (ec53021_3611_1_577 ec53021_3611_1_69 ec53021_3611_1_133 (nat_lit 20493) (ec53021_3611_1_558 (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53021_3611_1_844)) (ec53021_3611_1_580 ec53021_3611_1_39 ec53021_3611_1_179 (nat_lit 12800) (ec53021_3611_1_565 ec53021_3611_1_17 ec53021_3611_1_39 ec53021_3611_1_194 ec53021_3611_1_789)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_3611_1_569 ec53021_3611_1_354 ec53021_3611_1_368 Bool.true Bool.false (ec53021_3611_1_579 ec53021_3611_1_332 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_3611_1_569 ec53021_3611_1_119 ec53021_3611_1_309 ec53021_3611_1_192 ec53021_3611_1_256 (ec53021_3611_1_580 ec53021_3611_1_69 ec53021_3611_1_153 (nat_lit 69) (ec53021_3611_1_565 (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53021_3611_1_844)) (ec53021_3611_1_577 ec53021_3611_1_292 ec53021_3611_1_226 (nat_lit 100) (ec53021_3611_1_558 ec53021_3611_1_62 ec53021_3611_1_292 ec53021_3611_1_285 ec53021_3611_1_574)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec53021_3611_1_579 ec53021_3611_1_343 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53021_3611_1_569 ec53021_3611_1_301 ec53021_3611_1_78 ec53021_3611_1_253 ec53021_3611_1_236 (ec53021_3611_1_580 ec53021_3611_1_292 ec53021_3611_1_232 (nat_lit 594) (ec53021_3611_1_565 ec53021_3611_1_62 ec53021_3611_1_292 ec53021_3611_1_285 ec53021_3611_1_574)) (ec53021_3611_1_577 ec53021_3611_1_39 ec53021_3611_1_188 (nat_lit 256) (ec53021_3611_1_558 ec53021_3611_1_17 ec53021_3611_1_39 ec53021_3611_1_194 ec53021_3611_1_789)) ec53021_3611_1_208)))))) (ec53021_3611_1_438 ec53021_3611_1_333 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_3611_1_422 ec53021_3611_1_72 ec53021_3611_1_42 ec53021_3611_1_215 ec53021_3611_1_222 (ec53021_3611_1_435 ec53021_3611_1_39 ec53021_3611_1_175 (nat_lit 6) (ec53021_3611_1_421 ec53021_3611_1_13 ec53021_3611_1_39 ec53021_3611_1_190 ec53021_3611_1_726)) (ec53021_3611_1_420 ec53021_3611_1_51 ec53021_3611_1_42 ec53021_3611_1_289 ec53021_3611_1_419) ec53021_3611_1_109)))))) (ec53021_3611_1_557 ec53021_3611_1_502 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_3611_1_545 ec53021_3611_1_180 ec53021_3611_1_37 ec53021_3611_1_394 ec53021_3611_1_214 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec53021_3611_1_545 ec53021_3611_1_82 ec53021_3611_1_42 ec53021_3611_1_260 ec53021_3611_1_262 (ec53021_3611_1_553 ec53021_3611_1_43 ec53021_3611_1_248 (nat_lit 6) (ec53021_3611_1_547 ec53021_3611_1_49 ec53021_3611_1_43 ec53021_3611_1_288 ec53021_3611_1_775)) (ec53021_3611_1_547 ec53021_3611_1_88 ec53021_3611_1_42 ec53021_3611_1_367 ec53021_3611_1_546)) (ec53021_3611_1_544 ec53021_3611_1_20 ec53021_3611_1_37 ec53021_3611_1_177 ec53021_3611_1_846) ec53021_3611_1_207)))

theorem ec53021_3611_1_1033 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) (ec53021_3611_1_46 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_405 ec53021_3611_1_290) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_940 P r ec53021_3611_1_290 (ec53021_3611_1_46 P r) (ec53021_3611_1_871 P) (ec53021_3611_1_1028 P r)

theorem ec53021_3611_1_1034 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) ec53021_3611_1_290 (ec53021_3611_1_871 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_938 P r ec53021_3611_1_290 (ec53021_3611_1_46 P r) (ec53021_3611_1_871 P) (ec53021_3611_1_1028 P r)

theorem ec53021_3611_1_1035 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_46 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_405 ec53021_3611_1_290) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_936 P r ec53021_3611_1_290 (ec53021_3611_1_46 P r) (ec53021_3611_1_871 P) (ec53021_3611_1_1028 P r)

theorem ec53021_3611_1_1046 :
    @LT.lt.{0} Real Real.instLT ec53021_3611_1_120 ec53021_3611_1_71 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec53021_3611_1_144 ec53021_3611_1_455 (Nat.add ec53021_3611_1_387 ec53021_3611_1_678) ec53021_3611_1_120 ec53021_3611_1_71 (Nat.mul (nat_lit 3519) ec53021_3611_1_166) (Nat.mul (nat_lit 256) ec53021_3611_1_234) (ec53021_3611_1_552 ec53021_3611_1_69 ec53021_3611_1_166 (nat_lit 3519) (ec53021_3611_1_544 (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec53021_3611_1_873)) (ec53021_3611_1_553 ec53021_3611_1_37 ec53021_3611_1_234 (nat_lit 256) (ec53021_3611_1_547 ec53021_3611_1_20 ec53021_3611_1_37 ec53021_3611_1_177 ec53021_3611_1_846)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) ec53021_3611_1_1031

theorem ec53021_3611_1_1048 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) (ec53021_3611_1_401 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_405 ec53021_3611_1_280) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_940 P r ec53021_3611_1_280 (ec53021_3611_1_401 P) (ec53021_3611_1_849 P) (ec53021_3611_1_1034 P r)

theorem ec53021_3611_1_1049 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) ec53021_3611_1_280 (ec53021_3611_1_849 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_938 P r ec53021_3611_1_280 (ec53021_3611_1_401 P) (ec53021_3611_1_849 P) (ec53021_3611_1_1034 P r)

theorem ec53021_3611_1_1050 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_401 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_405 ec53021_3611_1_280) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_936 P r ec53021_3611_1_280 (ec53021_3611_1_401 P) (ec53021_3611_1_849 P) (ec53021_3611_1_1034 P r)

theorem ec53021_3611_1_1054 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3611_1_616 (Nat.add ec53021_3611_1_233 ec53021_3611_1_245) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_3611_1_616 ec53021_3611_1_120 ec53021_3611_1_71 ec53021_3611_1_233 ec53021_3611_1_245 (ec53021_3611_1_617 ec53021_3611_1_69 ec53021_3611_1_198 (nat_lit 3519) (ec53021_3611_1_604 ec53021_3611_1_14 ec53021_3611_1_69 ec53021_3611_1_372 ec53021_3611_1_812)) (ec53021_3611_1_618 ec53021_3611_1_37 ec53021_3611_1_212 (nat_lit 256) (ec53021_3611_1_610 ec53021_3611_1_47 ec53021_3611_1_37 ec53021_3611_1_448 ec53021_3611_1_612)) ec53021_3611_1_1046

theorem ec53021_3611_1_1055 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3611_1_616 ec53021_3611_1_323 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3611_1_616 (Nat.add ec53021_3611_1_347 ec53021_3611_1_323) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_3611_1_616 ec53021_3611_1_347 ec53021_3611_1_323 Bool.true Bool.false ec53021_3611_1_1054

theorem ec53021_3611_1_1056 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (ec53021_3611_1_52 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 ec53021_3611_1_446) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_980 P r C i ec53021_3611_1_446 (ec53021_3611_1_52 P r) (ec53021_3611_1_962 P r C i) (ec53021_3611_1_1030 P r C i)

theorem ec53021_3611_1_1057 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_446 (ec53021_3611_1_962 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_446 (ec53021_3611_1_52 P r) (ec53021_3611_1_962 P r C i) (ec53021_3611_1_1030 P r C i)

theorem ec53021_3611_1_1060 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_375 P)) ec53021_3611_1_603 → @Eq.{1} Real (ec53021_3611_1_401 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_375 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_560 ec53021_3611_1_603) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_947 P r (ec53021_3611_1_401 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_375 P)) ec53021_3611_1_560 ec53021_3611_1_603 (ec53021_3611_1_1050 P r)

theorem ec53021_3611_1_1061 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) (ec53021_3611_1_299 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_405 ec53021_3611_1_264) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_940 P r ec53021_3611_1_264 (ec53021_3611_1_299 P) (ec53021_3611_1_830 P) (ec53021_3611_1_1049 P r)

theorem ec53021_3611_1_1062 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_299 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_405 ec53021_3611_1_264) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_936 P r ec53021_3611_1_264 (ec53021_3611_1_299 P) (ec53021_3611_1_830 P) (ec53021_3611_1_1049 P r)

theorem ec53021_3611_1_1063 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) ec53021_3611_1_264 (ec53021_3611_1_830 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_938 P r ec53021_3611_1_264 (ec53021_3611_1_299 P) (ec53021_3611_1_830 P) (ec53021_3611_1_1049 P r)

theorem ec53021_3611_1_1064 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_102 P) ec53021_3611_1_33)) (Nat.add ec53021_3611_1_621 ec53021_3611_1_640) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_948 P r (ec53021_3611_1_102 P) ec53021_3611_1_33 ec53021_3611_1_621 ec53021_3611_1_640 (ec53021_3611_1_1021 P r) (ec53021_3611_1_936 P r ec53021_3611_1_364 ec53021_3611_1_33 (ec53021_3611_1_919 P r) (ec53021_3611_1_1007 P r))

theorem ec53021_3611_1_1071 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) ec53021_3611_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_405 ec53021_3611_1_250) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_940 P r ec53021_3611_1_250 ec53021_3611_1_39 (ec53021_3611_1_814 P) (ec53021_3611_1_1063 P r)

theorem ec53021_3611_1_1072 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) ec53021_3611_1_250 (ec53021_3611_1_814 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_938 P r ec53021_3611_1_250 ec53021_3611_1_39 (ec53021_3611_1_814 P) (ec53021_3611_1_1063 P r)

theorem ec53021_3611_1_1073 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3611_1_39) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_405 ec53021_3611_1_250) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_936 P r ec53021_3611_1_250 ec53021_3611_1_39 (ec53021_3611_1_814 P) (ec53021_3611_1_1063 P r)

theorem ec53021_3611_1_1081 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_3611_1_39)) (Nat.mul (nat_lit 6) ec53021_3611_1_516) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_945 P r ec53021_3611_1_39 ec53021_3611_1_516 (nat_lit 6) (ec53021_3611_1_1073 P r)

theorem ec53021_3611_1_1082 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) ec53021_3611_1_230 (ec53021_3611_1_788 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_938 P r ec53021_3611_1_230 ec53021_3611_1_42 (ec53021_3611_1_788 P) (ec53021_3611_1_1072 P r)

theorem ec53021_3611_1_1083 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3611_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_405 ec53021_3611_1_230) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_936 P r ec53021_3611_1_230 ec53021_3611_1_42 (ec53021_3611_1_788 P) (ec53021_3611_1_1072 P r)

theorem ec53021_3611_1_1084 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) ec53021_3611_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_405 ec53021_3611_1_230) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_940 P r ec53021_3611_1_230 ec53021_3611_1_42 (ec53021_3611_1_788 P) (ec53021_3611_1_1072 P r)

theorem ec53021_3611_1_1088 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_428 (ec53021_3611_1_959 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_428 (ec53021_3611_1_479 P r) (ec53021_3611_1_959 P r C i) (ec53021_3611_1_1057 P r C i)

theorem ec53021_3611_1_1095 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3611_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_405 ec53021_3611_1_181) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_936 P r ec53021_3611_1_181 ec53021_3611_1_37 (ec53021_3611_1_764 P) (ec53021_3611_1_1082 P r)

theorem ec53021_3611_1_1096 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) ec53021_3611_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_405 ec53021_3611_1_181) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_940 P r ec53021_3611_1_181 ec53021_3611_1_37 (ec53021_3611_1_764 P) (ec53021_3611_1_1082 P r)

theorem ec53021_3611_1_1097 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) ec53021_3611_1_181 (ec53021_3611_1_764 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_938 P r ec53021_3611_1_181 ec53021_3611_1_37 (ec53021_3611_1_764 P) (ec53021_3611_1_1082 P r)

theorem ec53021_3611_1_1105 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) ec53021_3611_1_145 (ec53021_3611_1_731 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_938 P r ec53021_3611_1_145 ec53021_3611_1_292 (ec53021_3611_1_731 P) (ec53021_3611_1_1097 P r)

theorem ec53021_3611_1_1106 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) ec53021_3611_1_292 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_405 ec53021_3611_1_145) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_940 P r ec53021_3611_1_145 ec53021_3611_1_292 (ec53021_3611_1_731 P) (ec53021_3611_1_1097 P r)

theorem ec53021_3611_1_1107 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3611_1_292) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_405 ec53021_3611_1_145) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_936 P r ec53021_3611_1_145 ec53021_3611_1_292 (ec53021_3611_1_731 P) (ec53021_3611_1_1097 P r)

theorem ec53021_3611_1_1115 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec53021_3611_1_292)) (Nat.mul (nat_lit 4) ec53021_3611_1_486) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_954 P r (nat_lit 4) (ec53021_3611_1_1107 P r)

theorem ec53021_3611_1_1117 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_3611_1_292)) (Nat.mul (nat_lit 594) ec53021_3611_1_486) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_954 P r (nat_lit 594) (ec53021_3611_1_1107 P r)

theorem ec53021_3611_1_1118 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) ec53021_3611_1_96 (ec53021_3611_1_532 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_938 P r ec53021_3611_1_96 (ec53021_3611_1_489 P) (ec53021_3611_1_532 P) (ec53021_3611_1_1105 P r)

theorem ec53021_3611_1_1119 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_489 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_405 ec53021_3611_1_96) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_936 P r ec53021_3611_1_96 (ec53021_3611_1_489 P) (ec53021_3611_1_532 P) (ec53021_3611_1_1105 P r)

theorem ec53021_3611_1_1120 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) (ec53021_3611_1_489 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_405 ec53021_3611_1_96) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_940 P r ec53021_3611_1_96 (ec53021_3611_1_489 P) (ec53021_3611_1_532 P) (ec53021_3611_1_1105 P r)

theorem ec53021_3611_1_1127 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_415 (ec53021_3611_1_958 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_415 (ec53021_3611_1_386 P) (ec53021_3611_1_958 P r C i) (ec53021_3611_1_1088 P r C i)

theorem ec53021_3611_1_1133 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_35 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_405 ec53021_3611_1_55) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_936 P r ec53021_3611_1_55 (ec53021_3611_1_35 P) ec53021_3611_1_444 (ec53021_3611_1_1118 P r)

theorem ec53021_3611_1_1134 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) (ec53021_3611_1_35 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_405 ec53021_3611_1_55) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_940 P r ec53021_3611_1_55 (ec53021_3611_1_35 P) ec53021_3611_1_444 (ec53021_3611_1_1118 P r)

theorem ec53021_3611_1_1135 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) ec53021_3611_1_55 ec53021_3611_1_444 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_938 P r ec53021_3611_1_55 (ec53021_3611_1_35 P) ec53021_3611_1_444 (ec53021_3611_1_1118 P r)

theorem ec53021_3611_1_1141 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) ec53021_3611_1_334 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_405 ec53021_3611_1_19) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_940 P r ec53021_3611_1_19 ec53021_3611_1_334 ec53021_3611_1_199 (ec53021_3611_1_1135 P r)

theorem ec53021_3611_1_1142 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r) ec53021_3611_1_19 ec53021_3611_1_199 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_938 P r ec53021_3611_1_19 ec53021_3611_1_334 ec53021_3611_1_199 (ec53021_3611_1_1135 P r)

theorem ec53021_3611_1_1143 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3611_1_334) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_405 ec53021_3611_1_19) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_936 P r ec53021_3611_1_19 ec53021_3611_1_334 ec53021_3611_1_199 (ec53021_3611_1_1135 P r)

theorem ec53021_3611_1_1144 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3611_1_308) ec53021_3611_1_500 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_35 P) ec53021_3611_1_308)) (Nat.add ec53021_3611_1_447 ec53021_3611_1_500) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_948 P r (ec53021_3611_1_35 P) ec53021_3611_1_308 ec53021_3611_1_447 ec53021_3611_1_500 (ec53021_3611_1_1133 P r)

theorem ec53021_3611_1_1152 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3611_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_405 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_936 P r (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 119073876)) (ec53021_3611_1_1142 P r)

theorem ec53021_3611_1_1153 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119073876) ec53021_3611_1_405 (ec53021_3611_1_932 P r)) ec53021_3611_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_405 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_940 P r (nat_lit 1) ec53021_3611_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 119073876)) (ec53021_3611_1_1142 P r)

theorem ec53021_3611_1_1155 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_3611_1_82 ec53021_3611_1_42)) (Nat.add ec53021_3611_1_650 ec53021_3611_1_508) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_948 P r ec53021_3611_1_82 ec53021_3611_1_42 ec53021_3611_1_650 ec53021_3611_1_508 (ec53021_3611_1_1010 P r) (ec53021_3611_1_1083 P r)

theorem ec53021_3611_1_1159 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_408 (ec53021_3611_1_957 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_408 (ec53021_3611_1_357 P) (ec53021_3611_1_957 P r C i) (ec53021_3611_1_1127 P r C i)

theorem ec53021_3611_1_1162 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53021_3611_1_69)) (Nat.mul (nat_lit 69) ec53021_3611_1_414) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_945 P r ec53021_3611_1_69 ec53021_3611_1_414 (nat_lit 69) (ec53021_3611_1_1152 P r)

theorem ec53021_3611_1_1170 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (ec53021_3611_1_401 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_375 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_560 ec53021_3611_1_603) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1060 P r (ec53021_3611_1_936 P r ec53021_3611_1_316 (ec53021_3611_1_375 P) (ec53021_3611_1_880 P r) (ec53021_3611_1_1020 P r))

theorem ec53021_3611_1_1171 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.add ec53021_3611_1_560 ec53021_3611_1_603) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1170 P r (ec53021_3611_1_384 P).1

theorem ec53021_3611_1_1177 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_937 P r) (Nat.mul (Nat.succ (nat_lit 6399)) ec53021_3611_1_742) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_949 P r ec53021_3611_1_742 Bool.false (nat_lit 6399) (ec53021_3611_1_1171 P r)

theorem ec53021_3611_1_1180 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_395 (ec53021_3611_1_956 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_395 (ec53021_3611_1_81 P r) (ec53021_3611_1_956 P r C i) (ec53021_3611_1_1159 P r C i)

theorem ec53021_3611_1_1181 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (ec53021_3611_1_81 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 ec53021_3611_1_395) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_980 P r C i ec53021_3611_1_395 (ec53021_3611_1_81 P r) (ec53021_3611_1_956 P r C i) (ec53021_3611_1_1159 P r C i)

theorem ec53021_3611_1_1198 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (ec53021_3611_1_270 P r C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 ec53021_3611_1_383) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_980 P r C i ec53021_3611_1_383 (ec53021_3611_1_270 P r C) (ec53021_3611_1_952 P r C i) (ec53021_3611_1_1180 P r C i)

theorem ec53021_3611_1_1199 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_383 (ec53021_3611_1_952 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_383 (ec53021_3611_1_270 P r C) (ec53021_3611_1_952 P r C i) (ec53021_3611_1_1180 P r C i)

theorem ec53021_3611_1_1200 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_270 P r C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 ec53021_3611_1_383) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_981 P r C i ec53021_3611_1_383 (ec53021_3611_1_270 P r C) (ec53021_3611_1_952 P r C i) (ec53021_3611_1_1180 P r C i)

theorem ec53021_3611_1_1208 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (ec53021_3611_1_81 P r) ec53021_3611_1_674 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_270 P r C) (ec53021_3611_1_81 P r)) (Nat.add ec53021_3611_1_670 ec53021_3611_1_674) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_992 P r C i (ec53021_3611_1_270 P r C) (ec53021_3611_1_81 P r) ec53021_3611_1_670 ec53021_3611_1_674 (ec53021_3611_1_1198 P r C i)

theorem ec53021_3611_1_1211 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_126 P C) (ec53021_3611_1_52 P r)) ec53021_3611_1_804 → @Eq.{1} Real (ec53021_3611_1_270 P r C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_126 P C) (ec53021_3611_1_52 P r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_669 ec53021_3611_1_804) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_989 P r C i (ec53021_3611_1_270 P r C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_126 P C) (ec53021_3611_1_52 P r)) ec53021_3611_1_669 ec53021_3611_1_804 (ec53021_3611_1_1200 P r C i)

theorem ec53021_3611_1_1214 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_361 (ec53021_3611_1_935 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_361 (ec53021_3611_1_344 P r C) (ec53021_3611_1_935 P r C i) (ec53021_3611_1_1199 P r C i)

theorem ec53021_3611_1_1215 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (ec53021_3611_1_344 P r C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 ec53021_3611_1_361) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_980 P r C i ec53021_3611_1_361 (ec53021_3611_1_344 P r C) (ec53021_3611_1_935 P r C i) (ec53021_3611_1_1199 P r C i)

theorem ec53021_3611_1_1216 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_344 P r C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 ec53021_3611_1_361) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_981 P r C i ec53021_3611_1_361 (ec53021_3611_1_344 P r C) (ec53021_3611_1_935 P r C i) (ec53021_3611_1_1199 P r C i)

theorem ec53021_3611_1_1221 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_270 P r C) (ec53021_3611_1_81 P r)) ec53021_3611_1_807 → @Eq.{1} Real (ec53021_3611_1_344 P r C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_270 P r C) (ec53021_3611_1_81 P r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_666 ec53021_3611_1_807) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_989 P r C i (ec53021_3611_1_344 P r C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_270 P r C) (ec53021_3611_1_81 P r)) ec53021_3611_1_666 ec53021_3611_1_807 (ec53021_3611_1_1216 P r C i)

theorem ec53021_3611_1_1224 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_74 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 ec53021_3611_1_349) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_981 P r C i ec53021_3611_1_349 (ec53021_3611_1_74 P C i) (ec53021_3611_1_931 P r C i) (ec53021_3611_1_1214 P r C i)

theorem ec53021_3611_1_1226 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_349 (ec53021_3611_1_931 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_349 (ec53021_3611_1_74 P C i) (ec53021_3611_1_931 P r C i) (ec53021_3611_1_1214 P r C i)

theorem ec53021_3611_1_1241 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_504 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 ec53021_3611_1_329) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_981 P r C i ec53021_3611_1_329 (ec53021_3611_1_504 P r) (ec53021_3611_1_925 P r C i) (ec53021_3611_1_1226 P r C i)

theorem ec53021_3611_1_1242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_329 (ec53021_3611_1_925 P r C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_329 (ec53021_3611_1_504 P r) (ec53021_3611_1_925 P r C i) (ec53021_3611_1_1226 P r C i)

theorem ec53021_3611_1_1251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_74 P C i)) ec53021_3611_1_664 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_504 P r) (ec53021_3611_1_74 P C i))) (Nat.add ec53021_3611_1_662 ec53021_3611_1_664) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_987 P r C i (ec53021_3611_1_504 P r) (ec53021_3611_1_74 P C i) ec53021_3611_1_662 ec53021_3611_1_664 (ec53021_3611_1_1241 P r C i)

theorem ec53021_3611_1_1255 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (ec53021_3611_1_593 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 ec53021_3611_1_320) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_980 P r C i ec53021_3611_1_320 (ec53021_3611_1_593 P r C i) (ec53021_3611_1_916 P r C) (ec53021_3611_1_1242 P r C i)

theorem ec53021_3611_1_1256 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_320 (ec53021_3611_1_916 P r C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_320 (ec53021_3611_1_593 P r C i) (ec53021_3611_1_916 P r C) (ec53021_3611_1_1242 P r C i)

theorem ec53021_3611_1_1257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_593 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3611_1_510 ec53021_3611_1_320) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_981 P r C i ec53021_3611_1_320 (ec53021_3611_1_593 P r C i) (ec53021_3611_1_916 P r C) (ec53021_3611_1_1242 P r C i)

theorem ec53021_3611_1_1264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (ec53021_3611_1_344 P r C) ec53021_3611_1_668 → @LT.lt.{0} Real Real.instLT (ec53021_3611_1_593 P r C i) (ec53021_3611_1_344 P r C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_657 ec53021_3611_1_668) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_990 P r C i (ec53021_3611_1_593 P r C i) (ec53021_3611_1_344 P r C) ec53021_3611_1_657 ec53021_3611_1_668 (ec53021_3611_1_1257 P r C i)

theorem ec53021_3611_1_1268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (ec53021_3611_1_126 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 ec53021_3611_1_303) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_980 P r C i ec53021_3611_1_303 (ec53021_3611_1_126 P C) (ec53021_3611_1_911 P r C) (ec53021_3611_1_1256 P r C i)

theorem ec53021_3611_1_1269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_303 (ec53021_3611_1_911 P r C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_303 (ec53021_3611_1_126 P C) (ec53021_3611_1_911 P r C) (ec53021_3611_1_1256 P r C i)

theorem ec53021_3611_1_1271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_937 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_35 P) ec53021_3611_1_308)) (Nat.add ec53021_3611_1_447 ec53021_3611_1_500) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3611_1_1144 P r (ec53021_3611_1_1115 P r)

theorem ec53021_3611_1_1274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (ec53021_3611_1_52 P r) ec53021_3611_1_699 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_126 P C) (ec53021_3611_1_52 P r)) (Nat.add ec53021_3611_1_656 ec53021_3611_1_699) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_992 P r C i (ec53021_3611_1_126 P C) (ec53021_3611_1_52 P r) ec53021_3611_1_656 ec53021_3611_1_699 (ec53021_3611_1_1268 P r C i)

theorem ec53021_3611_1_1277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_291 (ec53021_3611_1_886 P r C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_291 (ec53021_3611_1_443 P) (ec53021_3611_1_886 P r C) (ec53021_3611_1_1269 P r C i)

theorem ec53021_3611_1_1285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_277 (ec53021_3611_1_872 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_277 (ec53021_3611_1_556 P C) (ec53021_3611_1_872 P r) (ec53021_3611_1_1277 P r C i)

theorem ec53021_3611_1_1292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_268 (ec53021_3611_1_865 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_268 (ec53021_3611_1_32 P) (ec53021_3611_1_865 P r) (ec53021_3611_1_1285 P r C i)

theorem ec53021_3611_1_1297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_244 (ec53021_3611_1_843 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_244 (ec53021_3611_1_385 P) (ec53021_3611_1_843 P r) (ec53021_3611_1_1292 P r C i)

theorem ec53021_3611_1_1304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_210 (ec53021_3611_1_803 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_210 (ec53021_3611_1_441 P) (ec53021_3611_1_803 P r) (ec53021_3611_1_1297 P r C i)

theorem ec53021_3611_1_1308 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) ec53021_3611_1_173 (ec53021_3611_1_781 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_979 P r C i ec53021_3611_1_173 (ec53021_3611_1_6 P r) (ec53021_3611_1_781 P) (ec53021_3611_1_1304 P r C i)

theorem ec53021_3611_1_1314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3611_1_510 ec53021_3611_1_155) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_980 P r C i ec53021_3611_1_155 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec53021_3611_1_763 P) (ec53021_3611_1_1308 P r C i)

theorem ec53021_3611_1_1320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_270 P r C) (ec53021_3611_1_81 P r)) (Nat.add ec53021_3611_1_670 ec53021_3611_1_674) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1208 P r C i (ec53021_3611_1_1181 P r C i)

theorem ec53021_3611_1_1323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 16) ec53021_3611_1_598) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_997 P r C i (nat_lit 16) (ec53021_3611_1_1314 P r C i)

theorem ec53021_3611_1_1328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_126 P C) (ec53021_3611_1_52 P r)) (Nat.add ec53021_3611_1_656 ec53021_3611_1_699) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1274 P r C i (ec53021_3611_1_1056 P r C i)

theorem ec53021_3611_1_1345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3611_1_460 P r)) (ec53021_3611_1_513 ec53021_3611_1_503) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 354177486215223391175200) ec53021_3611_1_510 (Nat.add (Nat.add ec53021_3611_1_1001 ec53021_3611_1_1004) (Nat.mul (Nat.succ n) (Nat.add (ec53021_3611_1_513 ec53021_3611_1_503) ec53021_3611_1_607)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (Nat.add ec53021_3611_1_1001 ec53021_3611_1_1004) s → @LE.le.{0} Real Real.instLE (ec53021_3611_1_34 P) (ec53021_3611_1_460 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i) (Nat.add ec53021_3611_1_1001 ec53021_3611_1_1004) (ec53021_3611_1_34 P) (ec53021_3611_1_460 P r) ec53021_3611_1_607 (ec53021_3611_1_513 ec53021_3611_1_503) (ec53021_3611_1_1323 P r C i)

theorem ec53021_3611_1_1355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 354177486215223391175200) ec53021_3611_1_510 (Nat.add (Nat.add ec53021_3611_1_1001 ec53021_3611_1_1004) (Nat.mul (Nat.succ n) (Nat.add (ec53021_3611_1_513 ec53021_3611_1_503) ec53021_3611_1_607)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (Nat.add ec53021_3611_1_1001 ec53021_3611_1_1004) s → @LE.le.{0} Real Real.instLE (ec53021_3611_1_34 P) (ec53021_3611_1_460 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1345 P r C i (ec53021_3611_1_981 P r C i ec53021_3611_1_503 (ec53021_3611_1_460 P r) (ec53021_3611_1_967 P r C i) (ec53021_3611_1_982 P r C i))

theorem ec53021_3611_1_1356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 354177486215223391175200) ec53021_3611_1_510 (Nat.add (Nat.add ec53021_3611_1_1001 ec53021_3611_1_1004) (Nat.mul (Nat.succ (nat_lit 99)) (Nat.add (ec53021_3611_1_513 ec53021_3611_1_503) ec53021_3611_1_607)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (Nat.add ec53021_3611_1_1001 ec53021_3611_1_1004) s → @LE.le.{0} Real Real.instLE (ec53021_3611_1_34 P) (ec53021_3611_1_460 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1355 P r C i (nat_lit 99)

theorem ec53021_3611_1_1358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (Nat.add ec53021_3611_1_1001 ec53021_3611_1_1004) s → @LE.le.{0} Real Real.instLE (ec53021_3611_1_34 P) (ec53021_3611_1_460 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1356 P r C i (@Eq.refl.{1} Bool Bool.true)

theorem ec53021_3611_1_1359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 354177486215223391175200) ec53021_3611_1_510 (ec53021_3611_1_971 P r C i)) (Nat.add ec53021_3611_1_1001 ec53021_3611_1_1004) Bool.true → @LE.le.{0} Real Real.instLE (ec53021_3611_1_34 P) (ec53021_3611_1_460 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1358 P r C i Bool.true

theorem ec53021_3611_1_1364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT (ec53021_3611_1_593 P r C i) (ec53021_3611_1_344 P r C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_657 ec53021_3611_1_668) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1264 P r C i (ec53021_3611_1_1215 P r C i)

theorem ec53021_3611_1_1365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_504 P r) (ec53021_3611_1_74 P C i))) (Nat.add ec53021_3611_1_662 ec53021_3611_1_664) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1251 P r C i (ec53021_3611_1_1224 P r C i)

theorem ec53021_3611_1_1369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3611_1_978 P r C i) (ec53021_3611_1_593 P r C i) ec53021_3611_1_658 → @Eq.{1} Real (ec53021_3611_1_593 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_504 P r) (ec53021_3611_1_74 P C i)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_792 ec53021_3611_1_658) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_984 P r C i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_504 P r) (ec53021_3611_1_74 P C i)) (ec53021_3611_1_593 P r C i) ec53021_3611_1_792 ec53021_3611_1_658 (ec53021_3611_1_1365 P r C i)

theorem ec53021_3611_1_1400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3611_1_270 P r C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_126 P C) (ec53021_3611_1_52 P r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_669 ec53021_3611_1_804) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1211 P r C i (ec53021_3611_1_1328 P r C i)

theorem ec53021_3611_1_1402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_669 ec53021_3611_1_804) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1400 P r C i ((ec53021_3611_1_172 P r C).2.2.2.2.2.2.2.2.2.2.1 (ec53021_3611_1_856 P r C))

theorem ec53021_3611_1_1403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3611_1_344 P r C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_270 P r C) (ec53021_3611_1_81 P r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_666 ec53021_3611_1_807) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1221 P r C i (ec53021_3611_1_1320 P r C i)

theorem ec53021_3611_1_1404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_666 ec53021_3611_1_807) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1403 P r C i ((ec53021_3611_1_300 P r C).2.2.2.2.2.2.2.2.2.2.1 ((ec53021_3611_1_300 P r C).1 (ec53021_3611_1_856 P r C) (ec53021_3611_1_40 P r).1))

theorem ec53021_3611_1_1405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_3611_1_857) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_988 P r C i ec53021_3611_1_857 Bool.false (nat_lit 99) (ec53021_3611_1_1402 P r C i)

theorem ec53021_3611_1_1406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_3611_1_858) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_988 P r C i ec53021_3611_1_858 Bool.false (nat_lit 99) (ec53021_3611_1_1404 P r C i)

theorem ec53021_3611_1_1407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) ec53021_3611_1_890 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_861 ec53021_3611_1_890) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_983 P r C i ec53021_3611_1_861 ec53021_3611_1_890 Bool.false Bool.true (ec53021_3611_1_1405 P r C i)

theorem ec53021_3611_1_1408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) ec53021_3611_1_854 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_860 ec53021_3611_1_854) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_983 P r C i ec53021_3611_1_860 ec53021_3611_1_854 Bool.false Bool.true (ec53021_3611_1_1406 P r C i)

theorem ec53021_3611_1_1413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec53021_3611_1_593 P r C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3611_1_504 P r) (ec53021_3611_1_74 P C i)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_792 ec53021_3611_1_658) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1369 P r C i (ec53021_3611_1_1255 P r C i)

theorem ec53021_3611_1_1414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_792 ec53021_3611_1_658) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_1413 P r C i ((ec53021_3611_1_531 P r C i).2.2.2.2.2.2.2.2.2.2.1 (ec53021_3611_1_892 P r C i))

theorem ec53021_3611_1_1420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.mul (Nat.succ (nat_lit 99)) ec53021_3611_1_848) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_988 P r C i ec53021_3611_1_848 Bool.false (nat_lit 99) (ec53021_3611_1_1414 P r C i)

theorem ec53021_3611_1_1424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) ec53021_3611_1_796 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3611_1_978 P r C i) (Nat.add ec53021_3611_1_851 ec53021_3611_1_796) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec53021_3611_1_983 P r C i ec53021_3611_1_851 ec53021_3611_1_796 Bool.false Bool.true (ec53021_3611_1_1420 P r C i)

end Plan

/-! ## Assembling on common lists -/

/-! ## Invoking the construction at sufficiently large q -/

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


