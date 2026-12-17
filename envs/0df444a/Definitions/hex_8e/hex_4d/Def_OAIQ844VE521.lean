-- Prove2me | Definitions.hex_8e.hex_4d.Def_OAIQ844VE521
-- name    : OAIQ844VE521
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T04:52:41.153092+00:00
-- url     : https://prove2.me/theorems/8e4de6d3-0af9-56f8-b5d0-3ba29c202282
-- title:
--   Definitions bundle OAIQ844VE521 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 137 declarations of OpenAI's Lean: 62 definitions and 75 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_110`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_142`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_144`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_146`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_151`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_158`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_159`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_165`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_166`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_168`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_169`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_170`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_172`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_176`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_182`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_185`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_189`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_194`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_200`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_202`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_211`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_214` and 22 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE517` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE530`, `OAIQ844VE531` and `OAIQ844VE532`.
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
import Definitions.hex_6b.hex_d2.Def_OAIQ844VE517

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec85815_6426_1_2 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
theorem ec85815_6426_1_29 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
theorem ec85815_6426_1_32 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1

omit hf hc in
theorem ec85815_6426_1_35 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2.1

omit hf hc in
theorem ec85815_6426_1_36 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_6426_1_29 P).2

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_31 (nat_lit 1)

omit hf hc in
theorem ec85815_6426_1_59 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_14 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_14 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_14 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_14 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_14 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_14 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_14 P) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_14 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_14 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec85815_6426_1_14 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_31 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_79 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_62

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_80 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_77

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_62

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_53

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_77

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_60

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_88 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_57

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_57

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_53

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_60

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_96 :
    Nat :=
  ec85815_6426_1_95 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_97 :
    Nat :=
  ec85815_6426_1_92 (nat_lit 1)

omit hf hc in
theorem ec85815_6426_1_101 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec85815_6426_1_60) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec85815_6426_1_60 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec85815_6426_1_60 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 36) ec85815_6426_1_60

omit hf hc in
theorem ec85815_6426_1_102 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_6426_1_57), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_6426_1_57 s ec85815_6426_1_57 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec85815_6426_1_57

omit hf hc in
theorem ec85815_6426_1_103 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec85815_6426_1_60) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec85815_6426_1_60 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec85815_6426_1_60 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_60 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 36) ec85815_6426_1_60

omit hf hc in
theorem ec85815_6426_1_104 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec85815_6426_1_60) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec85815_6426_1_60 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec85815_6426_1_60 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_60 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 36) ec85815_6426_1_60

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_105 :
    Nat :=
  ec85815_6426_1_84 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_106 :
    Nat :=
  ec85815_6426_1_89 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_107 :
    Nat :=
  ec85815_6426_1_81 (nat_lit 1)

omit hf hc in
theorem ec85815_6426_1_109 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec85815_6426_1_60), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec85815_6426_1_60 s ec85815_6426_1_60 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 36) ec85815_6426_1_60

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_110 :
    Nat :=
  ec85815_6426_1_83 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_111 :
    Nat :=
  ec85815_6426_1_88 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_112 :
    Nat :=
  ec85815_6426_1_80 (nat_lit 1)

omit hf hc in
theorem ec85815_6426_1_114 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_6426_1_57) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_6426_1_57 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_6426_1_57 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec85815_6426_1_57

omit hf hc in
theorem ec85815_6426_1_115 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_6426_1_57) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_6426_1_57 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_6426_1_57 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec85815_6426_1_57

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_120 :
    Nat :=
  ec85815_6426_1_87 (nat_lit 1)

omit hf hc in
theorem ec85815_6426_1_122 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_6426_1_57) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_6426_1_57 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_6426_1_57 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec85815_6426_1_57 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_6426_1_57 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec85815_6426_1_57

omit hf hc in
theorem ec85815_6426_1_125 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_6426_1_57) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_6426_1_57 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_6426_1_57 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec85815_6426_1_57

omit hf hc in
theorem ec85815_6426_1_126 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_55 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_55 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_55 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_55 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_55 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_55 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_55 P) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_55 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_55 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec85815_6426_1_55 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_128 :
    Nat :=
  ec85815_6426_1_79 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_129 :
    Nat :=
  Nat.add ec85815_6426_1_64 (nat_lit 0)

omit hf hc in
theorem ec85815_6426_1_137 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) ec85815_6426_1_71)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ec85815_6426_1_71) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) ec85815_6426_1_71

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_138 :
    Nat :=
  Nat.add ec85815_6426_1_128 (nat_lit 0)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_139 :
    Nat :=
  ec85815_6426_1_89 ec85815_6426_1_15

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_140 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_6426_1_111

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_141 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_6426_1_97

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_142 :
    Nat :=
  ec85815_6426_1_95 ec85815_6426_1_17

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_143 :
    Nat :=
  ec85815_6426_1_88 ec85815_6426_1_15

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_144 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec85815_6426_1_105

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_146 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_6426_1_112

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_148 :
    Nat :=
  Nat.add ec85815_6426_1_120 (nat_lit 0)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_149 :
    Nat :=
  ec85815_6426_1_83 ec85815_6426_1_12

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_150 :
    Nat :=
  ec85815_6426_1_87 ec85815_6426_1_17

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_151 :
    Nat :=
  ec85815_6426_1_92 ec85815_6426_1_12

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_152 :
    Nat :=
  ec85815_6426_1_79 ec85815_6426_1_0

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_154 :
    Nat :=
  ec85815_6426_1_80 ec85815_6426_1_6

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_158 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_145

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_159 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_145

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_165 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_6426_1_142

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_166 :
    Nat :=
  Nat.mul (nat_lit 8) ec85815_6426_1_150

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_168 :
    Nat :=
  ec85815_6426_1_158 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_169 :
    Nat :=
  ec85815_6426_1_159 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_170 :
    Nat :=
  Nat.mul (nat_lit 5) ec85815_6426_1_152

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_172 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_6426_1_143

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_176 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec85815_6426_1_146

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_182 :
    Nat :=
  ec85815_6426_1_159 ec85815_6426_1_13

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_185 :
    Nat :=
  ec85815_6426_1_158 ec85815_6426_1_13

omit hf hc in
theorem ec85815_6426_1_187 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_14 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_14 P) ec85815_6426_1_65)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_14 P) ec85815_6426_1_65)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_6426_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_14 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_14 P) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_14 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_14 P) ec85815_6426_1_65) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_6426_1_59 P ec85815_6426_1_65 (@Eq.refl.{1} Bool Bool.true)).2

omit hf hc in
theorem ec85815_6426_1_188 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_14 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_14 P) ec85815_6426_1_69)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_14 P) ec85815_6426_1_69)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_6426_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_14 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_14 P) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_14 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_14 P) ec85815_6426_1_69) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_6426_1_59 P ec85815_6426_1_69 (@Eq.refl.{1} Bool Bool.true)).2

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_189 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7)) ec85815_6426_1_165

omit hf hc in
theorem ec85815_6426_1_191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_14 P) ec85815_6426_1_69)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_6426_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_14 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_6426_1_188 P).2.1

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_194 :
    Nat :=
  ec85815_6426_1_158 ec85815_6426_1_75

omit hf hc in
theorem ec85815_6426_1_196 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_55 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_55 P) ec85815_6426_1_71)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_55 P) ec85815_6426_1_71)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_6426_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_55 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_55 P) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_55 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_55 P) ec85815_6426_1_71) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_6426_1_126 P ec85815_6426_1_71 (@Eq.refl.{1} Bool Bool.true)).2

omit hf hc in
theorem ec85815_6426_1_197 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_55 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_55 P) ec85815_6426_1_58)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_55 P) ec85815_6426_1_58)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_6426_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_55 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_55 P) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_55 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_55 P) ec85815_6426_1_58) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_6426_1_126 P ec85815_6426_1_58 (@Eq.refl.{1} Bool Bool.true)).2

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_200 :
    Nat :=
  ec85815_6426_1_159 ec85815_6426_1_123

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_202 :
    Nat :=
  Nat.add ec85815_6426_1_149 ec85815_6426_1_110

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_211 :
    Nat :=
  Nat.add ec85815_6426_1_144 ec85815_6426_1_154

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_214 :
    Nat :=
  Nat.add ec85815_6426_1_166 ec85815_6426_1_96

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_216 :
    Nat :=
  Nat.add ec85815_6426_1_106 ec85815_6426_1_172

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_218 :
    Nat :=
  Nat.add ec85815_6426_1_170 ec85815_6426_1_107

omit hf hc in
theorem ec85815_6426_1_237 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec85815_6426_1_220 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_220 P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_220 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_6426_1_220 P))) (And (@LT.lt.{0} Real Real.instLT (ec85815_6426_1_220 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec85815_6426_1_220 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_220 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_6426_1_220 P))) (@LE.le.{0} Real Real.instLE (ec85815_6426_1_220 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec85815_6426_1_220 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec85815_6426_1_220 P)

omit hf hc in
theorem ec85815_6426_1_247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec85815_6426_1_53 (ec85815_6426_1_199 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec85815_6426_1_53 (ec85815_6426_1_199 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_53 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec85815_6426_1_53 (ec85815_6426_1_199 P)

omit hf hc in
theorem ec85815_6426_1_250 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec85815_6426_1_53 (ec85815_6426_1_199 P) ec85815_6426_1_53 (ec85815_6426_1_199 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec85815_6426_1_53 (ec85815_6426_1_199 P)

omit hf hc in
theorem ec85815_6426_1_251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec85815_6426_1_53 (ec85815_6426_1_199 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec85815_6426_1_53 (ec85815_6426_1_199 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_53 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec85815_6426_1_53 (ec85815_6426_1_199 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_256 :
    Nat :=
  Nat.add ec85815_6426_1_169 ec85815_6426_1_185

omit hf hc in
theorem ec85815_6426_1_258 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_249 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_6426_1_249 P)

omit hf hc in
theorem ec85815_6426_1_260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_206 f) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_93 P C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_206 f) (ec85815_6426_1_93 P C))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_206 f) → @LT.lt.{0} Real Real.instLT (ec85815_6426_1_93 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_206 f) (ec85815_6426_1_93 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_6426_1_206 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_93 P C) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_206 f) (ec85815_6426_1_93 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_6426_1_206 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec85815_6426_1_93 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_206 f) (ec85815_6426_1_93 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_206 f) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_93 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_206 f) (ec85815_6426_1_93 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_206 f) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_93 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_206 f) (ec85815_6426_1_93 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_6426_1_206 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_93 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_206 f) (ec85815_6426_1_93 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_6426_1_206 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_93 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_206 f) (ec85815_6426_1_93 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_206 f) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_206 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_206 f) (ec85815_6426_1_93 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_93 P C) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_93 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_206 f) (ec85815_6426_1_93 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_206 f) (ec85815_6426_1_93 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_206 f) (ec85815_6426_1_93 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_206 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_93 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_206 f) (ec85815_6426_1_93 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_206 f) (ec85815_6426_1_93 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_206 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_93 P C)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_6426_1_206 f) (ec85815_6426_1_93 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_263 :
    Nat :=
  Nat.add ec85815_6426_1_141 ec85815_6426_1_202

omit hf hc in
theorem ec85815_6426_1_265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec85815_6426_1_234) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec85815_6426_1_234 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_266 :
    Nat :=
  Nat.add ec85815_6426_1_140 ec85815_6426_1_216

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_270 :
    Nat :=
  Nat.add ec85815_6426_1_182 ec85815_6426_1_194

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_271 :
    Nat :=
  Nat.add ec85815_6426_1_200 ec85815_6426_1_168

omit hf hc in
theorem ec85815_6426_1_287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_6426_1_281 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_6426_1_281 P))) (ec85815_6426_1_281 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_6426_1_281 P)

omit hf hc in
theorem ec85815_6426_1_289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_6426_1_281 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_6426_1_287 P).1

omit hf hc in
theorem ec85815_6426_1_299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec85815_6426_1_292 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_292 P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_292 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_6426_1_292 P))) (And (@LT.lt.{0} Real Real.instLT (ec85815_6426_1_292 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec85815_6426_1_292 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_292 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_6426_1_292 P))) (@LE.le.{0} Real Real.instLE (ec85815_6426_1_292 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec85815_6426_1_292 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec85815_6426_1_292 P)

omit hf hc in
theorem ec85815_6426_1_304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_292 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_6426_1_292 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_6426_1_299 P).2.1

omit hf hc in
theorem ec85815_6426_1_305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_6426_1_302 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_302 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec85815_6426_1_302 P)

omit hf hc in
theorem ec85815_6426_1_307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_222 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec85815_6426_1_14 P) ec85815_6426_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1 (ec85815_6426_1_35 P)

omit hf hc in
theorem ec85815_6426_1_323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec85815_6426_1_31 (ec85815_6426_1_311 P) ec85815_6426_1_31 (ec85815_6426_1_311 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4) ec85815_6426_1_31 (ec85815_6426_1_311 P)

omit hf hc in
theorem ec85815_6426_1_325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec85815_6426_1_209 (ec85815_6426_1_231 P)) (ec85815_6426_1_231 P) Bool.false (nat_lit 8) (nat_lit 1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_6426_1_209 (ec85815_6426_1_231 P) Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 8))

omit hf hc in
theorem ec85815_6426_1_331 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_6426_1_77 ec85815_6426_1_314 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_6426_1_77 ec85815_6426_1_314) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec85815_6426_1_77 ec85815_6426_1_314

omit hf hc in
theorem ec85815_6426_1_334 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_6426_1_77 ec85815_6426_1_314 ec85815_6426_1_77 ec85815_6426_1_314 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec85815_6426_1_77 ec85815_6426_1_314

omit hf hc in
theorem ec85815_6426_1_336 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_6426_1_77 ec85815_6426_1_314 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_6426_1_77 ec85815_6426_1_314) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec85815_6426_1_77 ec85815_6426_1_314

omit hf hc in
theorem ec85815_6426_1_349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_249 P) ec85815_6426_1_141 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_249 P) ec85815_6426_1_202 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_249 P) (Nat.add ec85815_6426_1_141 ec85815_6426_1_202) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_6426_1_249 P) ec85815_6426_1_141 ec85815_6426_1_202

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_359 :
    Nat :=
  Nat.add ec85815_6426_1_270 ec85815_6426_1_256

omit hf hc in
theorem ec85815_6426_1_364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec85815_6426_1_62 (ec85815_6426_1_338 P) ec85815_6426_1_62 (ec85815_6426_1_338 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24) ec85815_6426_1_62 (ec85815_6426_1_338 P)

omit hf hc in
theorem ec85815_6426_1_366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_52 P) ec85815_6426_1_236) (ec85815_6426_1_52 P) Bool.false (nat_lit 1) (nat_lit 5) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec85815_6426_1_52 P) ec85815_6426_1_236 Bool.false (nat_lit 1) (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec85815_6426_1_208 Bool.false (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 5)))

omit hf hc in
theorem ec85815_6426_1_367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec85815_6426_1_62 (ec85815_6426_1_338 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec85815_6426_1_62 (ec85815_6426_1_338 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_62 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24) ec85815_6426_1_62 (ec85815_6426_1_338 P)

omit hf hc in
theorem ec85815_6426_1_368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec85815_6426_1_62 (ec85815_6426_1_338 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec85815_6426_1_62 (ec85815_6426_1_338 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_62 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24) ec85815_6426_1_62 (ec85815_6426_1_338 P)

omit hf hc in
theorem ec85815_6426_1_383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_93 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_6426_1_132 (ec85815_6426_1_93 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec85815_6426_1_132 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec85815_6426_1_132 ec85815_6426_1_94 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec85815_6426_1_76))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec85815_6426_1_76 (ec85815_6426_1_1 P C) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q_pos P C)).1

omit hf hc in
theorem ec85815_6426_1_385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec85815_6426_1_53 (ec85815_6426_1_199 P) ec85815_6426_1_12 (ec85815_6426_1_116 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec85815_6426_1_53 (ec85815_6426_1_199 P) ec85815_6426_1_12 (ec85815_6426_1_52 P) (ec85815_6426_1_116 P) (ec85815_6426_1_250 P)

omit hf hc in
theorem ec85815_6426_1_387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec85815_6426_1_53 (ec85815_6426_1_199 P)) (ec85815_6426_1_52 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_53 ec85815_6426_1_12) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_251 P ec85815_6426_1_12 (ec85815_6426_1_52 P) (ec85815_6426_1_116 P) (ec85815_6426_1_250 P)

omit hf hc in
theorem ec85815_6426_1_401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LE.le.{0} Real Real.instLE (ec85815_6426_1_285 P) f :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ @And.left (@LE.le.{0} Real Real.instLE (ec85815_6426_1_285 P) f) (@LE.le.{0} Real Real.instLE f (Real.exp (ec85815_6426_1_18 (ec85815_6426_1_195 P (@OfNat.ofNat.{0} Nat (nat_lit 230) (instOfNatNat (nat_lit 230))))))) hf

omit hf hc in
theorem ec85815_6426_1_444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_273 P C f) ec85815_6426_1_233) (ec85815_6426_1_273 P C f) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec85815_6426_1_273 P C f) ec85815_6426_1_233 Bool.false (nat_lit 1) (nat_lit 2) ec85815_6426_1_253

omit hf hc in
theorem ec85815_6426_1_462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec85815_6426_1_60 (ec85815_6426_1_436 P) ec85815_6426_1_60 (ec85815_6426_1_436 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_109 (ec85815_6426_1_436 P)

omit hf hc in
theorem ec85815_6426_1_464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec85815_6426_1_60 (ec85815_6426_1_436 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec85815_6426_1_60 (ec85815_6426_1_436 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_60 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_103 (ec85815_6426_1_436 P)

omit hf hc in
theorem ec85815_6426_1_470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec85815_6426_1_60 (ec85815_6426_1_436 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec85815_6426_1_60 (ec85815_6426_1_436 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_60 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_104 (ec85815_6426_1_436 P)

omit hf hc in
theorem ec85815_6426_1_472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_329 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_302 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_329 P) (ec85815_6426_1_302 P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_329 P) → @LT.lt.{0} Real Real.instLT (ec85815_6426_1_302 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_329 P) (ec85815_6426_1_302 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_6426_1_329 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_302 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_329 P) (ec85815_6426_1_302 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_6426_1_329 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec85815_6426_1_302 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_329 P) (ec85815_6426_1_302 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_329 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_302 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_329 P) (ec85815_6426_1_302 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_329 P) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_302 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_329 P) (ec85815_6426_1_302 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_6426_1_329 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_302 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_329 P) (ec85815_6426_1_302 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_6426_1_329 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_302 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_329 P) (ec85815_6426_1_302 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_329 P) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_329 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_329 P) (ec85815_6426_1_302 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_302 P) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_302 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_329 P) (ec85815_6426_1_302 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_329 P) (ec85815_6426_1_302 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_329 P) (ec85815_6426_1_302 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_329 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_302 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_329 P) (ec85815_6426_1_302 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_329 P) (ec85815_6426_1_302 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_329 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_302 P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_6426_1_329 P) (ec85815_6426_1_302 P)

omit hf hc in
theorem ec85815_6426_1_482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec85815_6426_1_53 (ec85815_6426_1_199 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_53 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_251 P (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec85815_6426_1_385 P)

omit hf hc in
theorem ec85815_6426_1_498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec85815_6426_1_297 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec85815_6426_1_240 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_6426_1_297 P) (ec85815_6426_1_240 P) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_6426_1_94 (ec85815_6426_1_240 P) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

omit hf hc in
theorem ec85815_6426_1_503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 4) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec85815_6426_1_286 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec85815_6426_1_52 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_6426_1_286 P) (ec85815_6426_1_52 P) Bool.false (nat_lit 1) (nat_lit 4) (ec85815_6426_1_366 P)

omit hf hc in
theorem ec85815_6426_1_517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_6426_1_57 (ec85815_6426_1_507 P C f) ec85815_6426_1_57 (ec85815_6426_1_507 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_6426_1_102 (ec85815_6426_1_507 P C f)

omit hf hc in
theorem ec85815_6426_1_519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_6426_1_57 (ec85815_6426_1_507 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_6426_1_57 (ec85815_6426_1_507 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_57 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_6426_1_115 (ec85815_6426_1_507 P C f)

omit hf hc in
theorem ec85815_6426_1_520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_6426_1_57 (ec85815_6426_1_507 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_6426_1_57 (ec85815_6426_1_507 P C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_57 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_6426_1_114 (ec85815_6426_1_507 P C f)

omit hf hc in
theorem ec85815_6426_1_531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_483 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_483 P) (ec85815_6426_1_210 P))) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_483 P) (ec85815_6426_1_210 P))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (ec85815_6426_1_210 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_483 P)))) (And (@LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (ec85815_6426_1_210 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_483 P) (ec85815_6426_1_210 P)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_483 P) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_483 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec85815_6426_1_210 P)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_483 P) (ec85815_6426_1_210 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec85815_6426_1_483 P) (ec85815_6426_1_210 P)).2

omit hf hc in
theorem ec85815_6426_1_533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_6426_1_483 P) (ec85815_6426_1_210 P))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (ec85815_6426_1_210 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_483 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_6426_1_531 P).2.1

omit hf hc in
theorem ec85815_6426_1_547 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec85815_6426_1_329 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 8) (ec85815_6426_1_231 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_6426_1_329 P) (ec85815_6426_1_231 P) Bool.false (nat_lit 8) (nat_lit 0) (ec85815_6426_1_325 P)

omit hf hc in
theorem ec85815_6426_1_578 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_6426_1_77 ec85815_6426_1_314 ec85815_6426_1_6 ec85815_6426_1_162 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec85815_6426_1_77 ec85815_6426_1_314 ec85815_6426_1_6 ec85815_6426_1_255 ec85815_6426_1_162 ec85815_6426_1_334

omit hf hc in
theorem ec85815_6426_1_588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero f :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_285 P) f (ec85815_6426_1_289 P) (ec85815_6426_1_401 P f hf)

omit hf hc in
theorem ec85815_6426_1_613 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec85815_6426_1_62 (ec85815_6426_1_338 P) ec85815_6426_1_0 (ec85815_6426_1_157 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24) ec85815_6426_1_62 (ec85815_6426_1_338 P) ec85815_6426_1_0 (ec85815_6426_1_286 P) (ec85815_6426_1_157 P) (ec85815_6426_1_364 P)

omit hf hc in
theorem ec85815_6426_1_655 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_249 P) (Nat.add ec85815_6426_1_149 ec85815_6426_1_110) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_6426_1_249 P) (ec85815_6426_1_52 P) (ec85815_6426_1_9 P) ec85815_6426_1_149 ec85815_6426_1_110 (ec85815_6426_1_247 P ec85815_6426_1_12 (ec85815_6426_1_52 P) (ec85815_6426_1_116 P) (ec85815_6426_1_250 P)) (ec85815_6426_1_247 P (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec85815_6426_1_385 P)) (ec85815_6426_1_2 P)

omit hf hc in
theorem ec85815_6426_1_685 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_206 f) (ec85815_6426_1_93 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ (ec85815_6426_1_260 P C f).1 ((ec85815_6426_1_175 f).1 (ec85815_6426_1_588 P f hf)) (ec85815_6426_1_383 P C)

omit hf hc in
theorem ec85815_6426_1_693 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec85815_6426_1_60 (ec85815_6426_1_436 P) ec85815_6426_1_17 (ec85815_6426_1_352 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_101 (ec85815_6426_1_436 P) ec85815_6426_1_17 (ec85815_6426_1_231 P) (ec85815_6426_1_352 P) (ec85815_6426_1_462 P)

omit hf hc in
theorem ec85815_6426_1_714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec85815_6426_1_145 (ec85815_6426_1_712 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec85815_6426_1_145 (ec85815_6426_1_712 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec85815_6426_1_145 (ec85815_6426_1_712 P)

omit hf hc in
theorem ec85815_6426_1_715 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec85815_6426_1_145 (ec85815_6426_1_712 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec85815_6426_1_145 (ec85815_6426_1_712 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_145 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec85815_6426_1_145 (ec85815_6426_1_712 P)

omit hf hc in
theorem ec85815_6426_1_716 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec85815_6426_1_145 (ec85815_6426_1_712 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec85815_6426_1_145 (ec85815_6426_1_712 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_145 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec85815_6426_1_145 (ec85815_6426_1_712 P)

omit hf hc in
theorem ec85815_6426_1_718 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec85815_6426_1_145 (ec85815_6426_1_712 P) ec85815_6426_1_145 (ec85815_6426_1_712 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec85815_6426_1_145 (ec85815_6426_1_712 P)

omit hf hc in
theorem ec85815_6426_1_719 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_717 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_717 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_717 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_6426_1_717 P)

omit hf hc in
theorem ec85815_6426_1_727 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_6426_1_57 (ec85815_6426_1_507 P C f) ec85815_6426_1_15 (ec85815_6426_1_298 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_6426_1_125 (ec85815_6426_1_507 P C f) ec85815_6426_1_15 (ec85815_6426_1_377 P C f) (ec85815_6426_1_298 P C f) (ec85815_6426_1_517 P C f)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


