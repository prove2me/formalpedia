-- Prove2me | Definitions.hex_7b.hex_b0.Def_OAIQ844VE465
-- name    : OAIQ844VE465
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T01:11:12.427662+00:00
-- url     : https://prove2.me/theorems/7bb04872-1ef8-555c-8bc9-f604dfe23f88
-- title:
--   Definitions bundle OAIQ844VE465 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 154 declarations of OpenAI's Lean: 62 definitions and 92 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_168`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_166`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_168`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_170`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_171`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_175`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_176`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_180`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_183`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_185`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_186`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_189`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_191`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_192`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_195`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_197`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_198`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_200`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_201`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_204`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_205`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_207`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_211`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_212`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_215`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_216`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_217`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_219`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_222`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_224`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_227`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_229`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_230`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_232`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_233`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_236`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_237`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_238`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_241` and 22 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE454` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE473`, `OAIQ844VE474` and `OAIQ844VE475`.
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
import Definitions.hex_44.hex_a8.Def_OAIQ844VE454

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on Hermite transport after congruence correction

At interpolation parameter `f` the jet length is about `f^5 * q`.
The resulting normalized leakage, including the correction, is at
most `f^4`. The target shifts have absolute value at most `exp (f^100 * H)`.
The helpers use smaller shifts, of log size at most `span P 360`.
The row sums of each corrected matrix have log size at most `f^4`
times the rate at its label.

The uncorrected estimate is `ABC.Transport.Hermite.Fits.good`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

section

end

open Hermite Filter

variable {P : ProbeParameters} {C : Setup P} {f : ℝ} {m ν : ℕ}

variable (hf : InterpolationScale P f) (hc : Count C f m ν)
include hf hc

omit hf hc in
@[reducible] noncomputable def ec85815_4058_1_168 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4058_1_166

omit hf hc in
theorem ec85815_4185_1_8 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.huge P C

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_41 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_35

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_35

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_44 :
    Nat :=
  ec85815_4185_1_41 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_48 :
    Nat :=
  ec85815_4185_1_43 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_53 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4185_1_44

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_54 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec85815_4185_1_48

omit hf hc in
theorem ec85815_4185_1_55 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec85815_4185_1_2 P C) ec85815_4185_1_30)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (ec85815_4185_1_2 P C)) ec85815_4185_1_30) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec85815_4185_1_2 P C) ec85815_4185_1_30

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_57 :
    Nat :=
  ec85815_4185_1_41 ec85815_4185_1_9

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_68 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec85815_4185_1_53

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_85 :
    Nat :=
  Nat.add ec85815_4185_1_54 ec85815_4185_1_57

omit hf hc in
theorem ec85815_4185_1_91 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_4185_1_86 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_4185_1_86 P))) (ec85815_4185_1_86 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_4185_1_86 P)

omit hf hc in
theorem ec85815_4185_1_98 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_4185_1_86 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_4185_1_91 P).1

omit hf hc in
theorem ec85815_4185_1_116 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4185_1_83 f) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4185_1_37 P C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4185_1_83 f) (ec85815_4185_1_37 P C))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4185_1_83 f) → @LT.lt.{0} Real Real.instLT (ec85815_4185_1_37 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4185_1_83 f) (ec85815_4185_1_37 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_4185_1_83 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4185_1_37 P C) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4185_1_83 f) (ec85815_4185_1_37 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_4185_1_83 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec85815_4185_1_37 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4185_1_83 f) (ec85815_4185_1_37 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4185_1_83 f) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4185_1_37 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4185_1_83 f) (ec85815_4185_1_37 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4185_1_83 f) → @LE.le.{0} Real Real.instLE (ec85815_4185_1_37 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4185_1_83 f) (ec85815_4185_1_37 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4185_1_83 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4185_1_37 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4185_1_83 f) (ec85815_4185_1_37 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4185_1_83 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_4185_1_37 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4185_1_83 f) (ec85815_4185_1_37 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4185_1_83 f) → @LE.le.{0} Real Real.instLE (ec85815_4185_1_83 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4185_1_83 f) (ec85815_4185_1_37 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4185_1_37 P C) → @LE.le.{0} Real Real.instLE (ec85815_4185_1_37 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4185_1_83 f) (ec85815_4185_1_37 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4185_1_83 f) (ec85815_4185_1_37 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4185_1_83 f) (ec85815_4185_1_37 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4185_1_83 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4185_1_37 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4185_1_83 f) (ec85815_4185_1_37 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4185_1_83 f) (ec85815_4185_1_37 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4185_1_83 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4185_1_37 P C)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_4185_1_83 f) (ec85815_4185_1_37 P C)

omit hf hc in
theorem ec85815_4185_1_119 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec85815_4185_1_103) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec85815_4185_1_103 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

omit hf hc in
theorem ec85815_4185_1_133 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_4185_1_128 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_4185_1_128 P))) (ec85815_4185_1_128 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_4185_1_128 P)

omit hf hc in
theorem ec85815_4185_1_134 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_4185_1_128 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_4185_1_133 P).1

omit hf hc in
theorem ec85815_4185_1_145 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_4185_1_35 ec85815_4185_1_140 ec85815_4185_1_35 ec85815_4185_1_140 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec85815_4185_1_35 ec85815_4185_1_140

omit hf hc in
theorem ec85815_4185_1_147 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_4185_1_35 ec85815_4185_1_140 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_4185_1_35 ec85815_4185_1_140) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_35 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec85815_4185_1_35 ec85815_4185_1_140

omit hf hc in
theorem ec85815_4185_1_148 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_4185_1_35 ec85815_4185_1_140 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_4185_1_35 ec85815_4185_1_140) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_35 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec85815_4185_1_35 ec85815_4185_1_140

omit hf hc in
theorem ec85815_4185_1_152 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4185_1_37 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4185_1_96 P) (ec85815_4185_1_37 P C) (ec85815_4185_1_98 P) (ec85815_4185_1_8 P C)

omit hf hc in
theorem ec85815_4185_1_162 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LE.le.{0} Real Real.instLE (ec85815_4185_1_131 P) f :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ @And.left (@LE.le.{0} Real Real.instLE (ec85815_4185_1_131 P) f) (@LE.le.{0} Real Real.instLE f (Real.exp (ec85815_4185_1_16 (ec85815_4185_1_77 P (@OfNat.ofNat.{0} Nat (nat_lit 230) (instOfNatNat (nat_lit 230))))))) hf

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_166 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_168 :
    Nat :=
  ec85815_4185_1_166 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_170 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_4185_1_168

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_171 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_12

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_175 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_28

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_176 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_4185_1_171

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_180 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_49

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_183 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_59

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_185 :
    Nat :=
  Nat.mul (nat_lit 594) ec85815_4185_1_180

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_186 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_4185_1_183

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_189 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_62

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_191 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_71

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_192 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_78

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_193 :
    Nat :=
  Nat.mul (nat_lit 10000) ec85815_4185_1_191

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_195 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_81

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_197 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_4185_1_192

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_198 :
    Nat :=
  Nat.mul (nat_lit 300) ec85815_4185_1_195

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_200 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_89

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_201 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_99

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_204 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_110

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_205 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_112

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_207 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_118

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_211 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_122

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_212 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_124

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_215 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_4185_1_212

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_216 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_129

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_217 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_135

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_219 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_137

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_222 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_138

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_224 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_139

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_227 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_141

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_229 :
    Nat :=
  Nat.mul (nat_lit 10) ec85815_4185_1_227

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_230 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_142

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_232 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_144

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_233 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_4185_1_230

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_236 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_4185_1_232

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_237 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_149

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_238 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_151

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_241 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_153

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_243 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_154

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_246 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_155

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_248 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_156

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_250 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_157

omit hf hc in
theorem ec85815_4185_1_251 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_4185_1_35 ec85815_4185_1_140 ec85815_4185_1_9 ec85815_4185_1_60 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec85815_4185_1_35 ec85815_4185_1_140 ec85815_4185_1_9 ec85815_4185_1_113 ec85815_4185_1_60 ec85815_4185_1_145

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_252 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_159

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_255 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_160

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_256 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_161

omit hf hc in
theorem ec85815_4185_1_258 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero f :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4185_1_131 P) f (ec85815_4185_1_134 P) (ec85815_4185_1_162 P f hf)

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_260 :
    Nat :=
  ec85815_4185_1_166 ec85815_4185_1_163

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_262 :
    Nat :=
  Nat.add ec85815_4185_1_176 ec85815_4185_1_175

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_302 :
    Nat :=
  Nat.add ec85815_4185_1_222 ec85815_4185_1_224

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_305 :
    Nat :=
  ec85815_4185_1_15 ec85815_4185_1_302

omit hf hc in
theorem ec85815_4185_1_386 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4185_1_113 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec85815_4185_1_35 ec85815_4185_1_140 (Nat.add ec85815_4185_1_68 ec85815_4185_1_85) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4185_1_113 (nat_lit 0) (ec85815_4185_1_43 ec85815_4185_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec85815_4185_1_146) (ec85815_4185_1_147 ec85815_4185_1_9 ec85815_4185_1_113 ec85815_4185_1_60 ec85815_4185_1_145) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_4185_1_146 ec85815_4185_1_68 ec85815_4185_1_85 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_4185_1_146 ec85815_4185_1_53 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_4185_1_146 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4185_1_38 (nat_lit 0) ec85815_4185_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec85815_4185_1_146) (ec85815_4185_1_148 (nat_lit 1) ec85815_4185_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec85815_4185_1_251) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec85815_4185_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec85815_4185_1_38) ec85815_4185_1_113 ec85815_4185_1_54 ec85815_4185_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_4185_1_146 ec85815_4185_1_38 ec85815_4185_1_48 (nat_lit 1000000) (ec85815_4185_1_147 (nat_lit 1) ec85815_4185_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec85815_4185_1_251)) (ec85815_4185_1_148 ec85815_4185_1_9 ec85815_4185_1_113 ec85815_4185_1_60 ec85815_4185_1_145) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec85815_4185_1_113 ec85815_4185_1_38 Bool.false (nat_lit 1000000) (nat_lit 0) ec85815_4185_1_107)))

omit hf hc in
theorem ec85815_4185_1_396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 66856423085444118768572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66856423085444118768572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 66856423085444118768572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 66856423085444118768572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66856423085444118768572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 66856423085444118768572) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 66856423085444118768572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66856423085444118768572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 66856423085444118768572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_4185_1_397 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_4185_1_397 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4185_1_397 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_4185_1_397 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_4185_1_397 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_4185_1_397 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_4185_1_397 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4185_1_397 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_163 (ec85815_4185_1_394 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_163 ec85815_4185_1_18 (ec85815_4185_1_394 P C f m ν) (ec85815_4185_1_400 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_161 (ec85815_4185_1_393 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_161 ec85815_4185_1_17 (ec85815_4185_1_393 P C f m ν) (ec85815_4185_1_415 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_160 (ec85815_4185_1_391 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_160 (ec85815_4185_1_75 m ν) (ec85815_4185_1_391 P C f m ν) (ec85815_4185_1_416 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_75 m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_160) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_160 (ec85815_4185_1_75 m ν) (ec85815_4185_1_391 P C f m ν) (ec85815_4185_1_416 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_159 (ec85815_4185_1_390 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_159 (ec85815_4185_1_115 P C) (ec85815_4185_1_390 P C f m ν) (ec85815_4185_1_423 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_115 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_159) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_159 (ec85815_4185_1_115 P C) (ec85815_4185_1_390 P C f m ν) (ec85815_4185_1_423 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_150 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_157) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_157 (ec85815_4185_1_150 f) (ec85815_4185_1_388 P C f m ν) (ec85815_4185_1_426 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_157 (ec85815_4185_1_388 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_157 (ec85815_4185_1_150 f) (ec85815_4185_1_388 P C f m ν) (ec85815_4185_1_426 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_150 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_157) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_157 (ec85815_4185_1_150 f) (ec85815_4185_1_388 P C f m ν) (ec85815_4185_1_426 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_156 (ec85815_4185_1_387 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_156 (ec85815_4185_1_46 P) (ec85815_4185_1_387 P C f m ν) (ec85815_4185_1_431 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_46 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_156) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_156 (ec85815_4185_1_46 P) (ec85815_4185_1_387 P C f m ν) (ec85815_4185_1_431 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_46 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_156) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_156 (ec85815_4185_1_46 P) (ec85815_4185_1_387 P C f m ν) (ec85815_4185_1_431 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_155 (ec85815_4185_1_385 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_155 ec85815_4185_1_117 (ec85815_4185_1_385 P C f m ν) (ec85815_4185_1_434 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4185_1_117) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_155) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_155 ec85815_4185_1_117 (ec85815_4185_1_385 P C f m ν) (ec85815_4185_1_434 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_36 ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_154) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_154 (ec85815_4185_1_36 ν) (ec85815_4185_1_384 P C f m ν) (ec85815_4185_1_439 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_36 ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_154) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_154 (ec85815_4185_1_36 ν) (ec85815_4185_1_384 P C f m ν) (ec85815_4185_1_439 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_154 (ec85815_4185_1_384 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_154 (ec85815_4185_1_36 ν) (ec85815_4185_1_384 P C f m ν) (ec85815_4185_1_439 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_39 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_153) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_153 (ec85815_4185_1_39 m) (ec85815_4185_1_382 P C f m ν) (ec85815_4185_1_444 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_39 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_153) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_153 (ec85815_4185_1_39 m) (ec85815_4185_1_382 P C f m ν) (ec85815_4185_1_444 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_153 (ec85815_4185_1_382 P C f m ν) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_153 (ec85815_4185_1_39 m) (ec85815_4185_1_382 P C f m ν) (ec85815_4185_1_444 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_80 m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_151) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_151 (ec85815_4185_1_80 m ν) (ec85815_4185_1_379 P C f) (ec85815_4185_1_449 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_151 (ec85815_4185_1_379 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_151 (ec85815_4185_1_80 m ν) (ec85815_4185_1_379 P C f) (ec85815_4185_1_449 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_149 (ec85815_4185_1_377 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_149 (ec85815_4185_1_114 P C) (ec85815_4185_1_377 P C f) (ec85815_4185_1_454 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_144 (ec85815_4185_1_375 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_144 (ec85815_4185_1_23 P) (ec85815_4185_1_375 P C f) (ec85815_4185_1_459 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_142 (ec85815_4185_1_373 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_142 (ec85815_4185_1_100 P) (ec85815_4185_1_373 P C f) (ec85815_4185_1_465 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_100 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_142) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_142 (ec85815_4185_1_100 P) (ec85815_4185_1_373 P C f) (ec85815_4185_1_465 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4185_1_100 P))) (Nat.mul (nat_lit 65536) ec85815_4185_1_230) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_405 P C f m ν (ec85815_4185_1_100 P) ec85815_4185_1_230 (nat_lit 65536) (ec85815_4185_1_469 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_141 (ec85815_4185_1_372 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_141 (ec85815_4185_1_6 f) (ec85815_4185_1_372 P C f) (ec85815_4185_1_467 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_139 (ec85815_4185_1_370 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_139 (ec85815_4185_1_97 f) (ec85815_4185_1_370 P C f) (ec85815_4185_1_472 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_111 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_138) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_138 (ec85815_4185_1_111 f) (ec85815_4185_1_368 P C f) (ec85815_4185_1_479 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_138 (ec85815_4185_1_368 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_138 (ec85815_4185_1_111 f) (ec85815_4185_1_368 P C f) (ec85815_4185_1_479 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_137 (ec85815_4185_1_365 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_137 (ec85815_4185_1_31 P) (ec85815_4185_1_365 P C f) (ec85815_4185_1_487 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_135 (ec85815_4185_1_363 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_135 (ec85815_4185_1_86 P) (ec85815_4185_1_363 P C f) (ec85815_4185_1_495 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_86 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_135) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_135 (ec85815_4185_1_86 P) (ec85815_4185_1_363 P C f) (ec85815_4185_1_495 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_129 (ec85815_4185_1_359 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_129 (ec85815_4185_1_104 P) (ec85815_4185_1_359 P C f) (ec85815_4185_1_500 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_124 (ec85815_4185_1_357 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_124 (ec85815_4185_1_52 P C) (ec85815_4185_1_357 P C f) (ec85815_4185_1_506 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_52 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_124 (ec85815_4185_1_52 P C) (ec85815_4185_1_357 P C f) (ec85815_4185_1_506 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_90 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_122) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_122 (ec85815_4185_1_90 f) (ec85815_4185_1_353 P C f) (ec85815_4185_1_512 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_122 (ec85815_4185_1_353 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_122 (ec85815_4185_1_90 f) (ec85815_4185_1_353 P C f) (ec85815_4185_1_512 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_130 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_118 (ec85815_4185_1_130 P C f) (ec85815_4185_1_348 P) (ec85815_4185_1_518 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_118 (ec85815_4185_1_348 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_118 (ec85815_4185_1_130 P C f) (ec85815_4185_1_348 P) (ec85815_4185_1_518 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_130 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_118 (ec85815_4185_1_130 P C f) (ec85815_4185_1_348 P) (ec85815_4185_1_518 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_112 (ec85815_4185_1_340 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_112 (ec85815_4185_1_132 P) (ec85815_4185_1_340 P) (ec85815_4185_1_524 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_110 (ec85815_4185_1_330 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_110 (ec85815_4185_1_136 P) (ec85815_4185_1_330 P) (ec85815_4185_1_529 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_99 (ec85815_4185_1_312 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_99 (ec85815_4185_1_120 P) (ec85815_4185_1_312 P) (ec85815_4185_1_533 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_89 (ec85815_4185_1_282 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_89 (ec85815_4185_1_125 P) (ec85815_4185_1_282 P) (ec85815_4185_1_536 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_27 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_81) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_81 (ec85815_4185_1_27 P) (ec85815_4185_1_271 P) (ec85815_4185_1_541 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_545 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_81 (ec85815_4185_1_271 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_81 (ec85815_4185_1_27 P) (ec85815_4185_1_271 P) (ec85815_4185_1_541 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4185_1_105 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4185_1_164 ec85815_4185_1_78) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_396 P C f m ν ec85815_4185_1_78 (ec85815_4185_1_105 P) (ec85815_4185_1_242 P) (ec85815_4185_1_545 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_78 (ec85815_4185_1_242 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_78 (ec85815_4185_1_105 P) (ec85815_4185_1_242 P) (ec85815_4185_1_545 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4185_1_105 P))) (Nat.mul (nat_lit 65536) ec85815_4185_1_192) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_405 P C f m ν (ec85815_4185_1_105 P) ec85815_4185_1_192 (nat_lit 65536) (ec85815_4185_1_548 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_552 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_71 (ec85815_4185_1_220 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_71 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4185_1_220 P) (ec85815_4185_1_550 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (ec85815_4185_1_95 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 ec85815_4185_1_62) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν ec85815_4185_1_62 (ec85815_4185_1_95 P) ec85815_4185_1_174 (ec85815_4185_1_552 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_62 ec85815_4185_1_174 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_62 (ec85815_4185_1_95 P) ec85815_4185_1_174 (ec85815_4185_1_552 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_59 ec85815_4185_1_158 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_59 ec85815_4185_1_20 ec85815_4185_1_158 (ec85815_4185_1_562 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_49 ec85815_4185_1_126 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_49 ec85815_4185_1_102 ec85815_4185_1_126 (ec85815_4185_1_565 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_28 ec85815_4185_1_92 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_28 ec85815_4185_1_24 ec85815_4185_1_92 (ec85815_4185_1_574 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) ec85815_4185_1_12 ec85815_4185_1_61 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_398 P C f m ν ec85815_4185_1_12 ec85815_4185_1_19 ec85815_4185_1_61 (ec85815_4185_1_581 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) ec85815_4185_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_399 P C f m ν (nat_lit 1) ec85815_4185_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 66856423085444118768572)) (ec85815_4185_1_589 P C f m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) (nat_lit 1)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
theorem ec27420_2864_1_573 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec27420_2864_1_76 ec27420_2864_1_532 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec27420_2864_1_76 ec27420_2864_1_532 d t :=
  ec27420_2864_1_128 ec27420_2864_1_532

omit hy in
theorem ec27420_2864_1_578 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec27420_2864_1_76 ec27420_2864_1_532 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec27420_2864_1_76 ec27420_2864_1_532) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_76 d) :=
  ec27420_2864_1_120 ec27420_2864_1_532

omit hy in
theorem ec27420_2864_1_585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec27420_2864_1_76 (ec27420_2864_1_551 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec27420_2864_1_76 (ec27420_2864_1_551 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_2864_1_128 (ec27420_2864_1_551 P)

omit hy in
theorem ec27420_2864_1_593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_591 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_591 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27420_2864_1_591 P)

omit hy in
theorem ec27420_2864_1_596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_591 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_591 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27420_2864_1_591 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


