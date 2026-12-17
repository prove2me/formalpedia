-- Prove2me | Definitions.hex_91.hex_41.Def_OAIQ844VE500
-- name    : OAIQ844VE500
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T03:03:10.235378+00:00
-- url     : https://prove2.me/theorems/9141c237-32cb-5c3d-834d-b2efe23ca57b
-- title:
--   Definitions bundle OAIQ844VE500 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 255 declarations of OpenAI's Lean: 185 definitions and 70 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_145`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_146`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_157`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_179`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_180`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_190`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_191`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_204`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_209`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_295`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_296`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_299`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_302`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_306`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_308`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_310`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_312`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_314`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_316`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_318`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_319`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_323`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_327`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_330`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_334`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_335`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_336`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_341`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_343`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_348`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_351`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_354`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_359`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_360` and 145 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE490`, `OAIQ844VE492` and `OAIQ844VE493` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE504`, `OAIQ844VE506`, `OAIQ844VE507` and `OAIQ844VE508`.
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
import Definitions.hex_b6.hex_8b.Def_OAIQ844VE490
import Definitions.hex_9b.hex_c0.Def_OAIQ844VE492
import Definitions.hex_98.hex_85.Def_OAIQ844VE493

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
@[reducible] noncomputable def ec85815_4825_1_50 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_33

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_52 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_40

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_33

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_40

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_62 :
    Nat :=
  ec85815_4825_1_54 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_65 :
    Nat :=
  ec85815_4825_1_50 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_66 :
    Nat :=
  ec85815_4825_1_58 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_79 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec85815_4825_1_65

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_80 :
    Nat :=
  ec85815_4825_1_58 ec85815_4825_1_20

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_81 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4825_1_62

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_82 :
    Nat :=
  ec85815_4825_1_52 ec85815_4825_1_20

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_88 :
    Nat :=
  ec85815_4825_1_54 ec85815_4825_1_4

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_91 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4825_1_80

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_97 :
    Nat :=
  Nat.mul (nat_lit 1000) ec85815_4825_1_82

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_102 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec85815_4825_1_81

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_114 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec85815_4825_1_91

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_132 :
    Nat :=
  Nat.add ec85815_4825_1_79 ec85815_4825_1_88

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_133 :
    Nat :=
  Nat.add ec85815_4825_1_97 ec85815_4825_1_66

omit hf hc in
theorem ec85815_4825_1_189 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_124 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ (ec85815_4825_1_170 P f).2.2.2.2.2.2.1

omit hf hc in
theorem ec85815_4825_1_190 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec85815_4825_1_154) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec85815_4825_1_154 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

omit hf hc in
theorem ec85815_4825_1_202 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_4825_1_191 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_4825_1_191 P))) (ec85815_4825_1_191 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_4825_1_191 P)

omit hf hc in
theorem ec85815_4825_1_204 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_4825_1_191 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_4825_1_202 P).1

omit hf hc in
theorem ec85815_4825_1_253 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_4825_1_33 ec85815_4825_1_240 ec85815_4825_1_33 ec85815_4825_1_240 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec85815_4825_1_33 ec85815_4825_1_240

omit hf hc in
theorem ec85815_4825_1_254 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_4825_1_33 ec85815_4825_1_240 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_4825_1_33 ec85815_4825_1_240) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_33 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec85815_4825_1_33 ec85815_4825_1_240

omit hf hc in
theorem ec85815_4825_1_257 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_4825_1_33 ec85815_4825_1_240 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_4825_1_33 ec85815_4825_1_240) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_33 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec85815_4825_1_33 ec85815_4825_1_240

omit hf hc in
theorem ec85815_4825_1_277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_248 f) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_59 P C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_248 f) (ec85815_4825_1_59 P C))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_248 f) → @LT.lt.{0} Real Real.instLT (ec85815_4825_1_59 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_248 f) (ec85815_4825_1_59 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_4825_1_248 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_59 P C) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_248 f) (ec85815_4825_1_59 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_4825_1_248 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec85815_4825_1_59 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_248 f) (ec85815_4825_1_59 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_248 f) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_59 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_248 f) (ec85815_4825_1_59 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_248 f) → @LE.le.{0} Real Real.instLE (ec85815_4825_1_59 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_248 f) (ec85815_4825_1_59 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4825_1_248 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_59 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_248 f) (ec85815_4825_1_59 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4825_1_248 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_4825_1_59 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_248 f) (ec85815_4825_1_59 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_248 f) → @LE.le.{0} Real Real.instLE (ec85815_4825_1_248 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_248 f) (ec85815_4825_1_59 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_59 P C) → @LE.le.{0} Real Real.instLE (ec85815_4825_1_59 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_248 f) (ec85815_4825_1_59 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_248 f) (ec85815_4825_1_59 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_248 f) (ec85815_4825_1_59 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_248 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_59 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_248 f) (ec85815_4825_1_59 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_248 f) (ec85815_4825_1_59 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_248 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_59 P C)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_4825_1_248 f) (ec85815_4825_1_59 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_295 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_292

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_296 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_292

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_299 :
    Nat :=
  ec85815_4825_1_296 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_302 :
    Nat :=
  ec85815_4825_1_295 (nat_lit 1)

omit hf hc in
theorem ec85815_4825_1_305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4825_1_59 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4825_1_72 (ec85815_4825_1_59 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec85815_4825_1_72 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec85815_4825_1_72 ec85815_4825_1_53 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec85815_4825_1_39))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec85815_4825_1_39 (ec85815_4825_1_2 P C) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q_pos P C)).1

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_306 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_8

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_308 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec85815_4825_1_302

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_310 :
    Nat :=
  Nat.mul (nat_lit 70) ec85815_4825_1_299

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_312 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4825_1_299

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_314 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_8

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_316 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_4825_1_314

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_318 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_42

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_319 :
    Nat :=
  Nat.mul (nat_lit 3) ec85815_4825_1_306

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_323 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_42

omit hf hc in
theorem ec85815_4825_1_326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4825_1_201 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec85815_4825_1_204 P) (ec85815_4825_1_25 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_327 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 119999821289)) ec85815_4825_1_312

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_330 :
    Nat :=
  Nat.mul (nat_lit 595) ec85815_4825_1_318

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_334 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_64

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_335 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_4825_1_323

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_336 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_64

omit hf hc in
theorem ec85815_4825_1_337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LE.le.{0} Real Real.instLE (ec85815_4825_1_221 P) f :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ @And.left (@LE.le.{0} Real Real.instLE (ec85815_4825_1_221 P) f) (@LE.le.{0} Real Real.instLE f (ec85815_4825_1_168 P)) hf

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_341 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_78

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_343 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_78

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_348 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_94

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_351 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_109

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_354 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_109

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_359 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_116

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_360 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_116

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_365 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_120

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_366 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_120

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_369 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_135

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_372 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_135

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_373 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_146

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_376 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_146

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_379 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_167

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_382 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_167

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_388 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_175

omit hf hc in
theorem ec85815_4825_1_389 :
    ∀ (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec85815_4825_1_40 (ec85815_4825_1_368 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec85815_4825_1_40 (ec85815_4825_1_368 f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_40 d) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4004) ec85815_4825_1_40 (ec85815_4825_1_368 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_390 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_175

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_397 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_182

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_398 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_182

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_401 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_196

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_403 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_196

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_404 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_211

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_406 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_211

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_411 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_218

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_413 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_218

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_415 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_225

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_416 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_225

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_418 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_229

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_419 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_229

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_421 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_235

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_422 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_235

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_423 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_237

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_425 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_237

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_427 :
    Nat :=
  Nat.mul (nat_lit 4) ec85815_4825_1_423

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_428 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_244

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_429 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_4825_1_425

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_430 :
    Nat :=
  Nat.mul (nat_lit 5) ec85815_4825_1_423

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_431 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_244

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_433 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_246

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_434 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_246

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_437 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_251

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_438 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_251

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_439 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_264

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_441 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_264

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_445 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_267

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_446 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_267

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_448 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_275

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_449 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_275

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_452 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_280

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_453 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_280

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_455 :
    Nat :=
  ec85815_4825_1_296 ec85815_4825_1_286

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_456 :
    Nat :=
  ec85815_4825_1_295 ec85815_4825_1_286

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_457 :
    Nat :=
  Nat.mul (nat_lit 3) ec85815_4825_1_452

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_468 :
    Nat :=
  Nat.add ec85815_4825_1_335 ec85815_4825_1_310

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_470 :
    Nat :=
  Nat.add ec85815_4825_1_308 ec85815_4825_1_336

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_471 :
    Nat :=
  Nat.add ec85815_4825_1_316 ec85815_4825_1_330

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_473 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2552)) ec85815_4825_1_468

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_474 :
    Nat :=
  ec85815_4825_1_0 ec85815_4825_1_470

omit hf hc in
theorem ec85815_4825_1_475 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_4825_1_33 ec85815_4825_1_240 ec85815_4825_1_4 ec85815_4825_1_95 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec85815_4825_1_33 ec85815_4825_1_240 ec85815_4825_1_4 ec85815_4825_1_177 ec85815_4825_1_95 ec85815_4825_1_253

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_476 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec85815_4825_1_471

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_477 :
    Nat :=
  Nat.add ec85815_4825_1_334 ec85815_4825_1_341

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_480 :
    Nat :=
  ec85815_4825_1_0 ec85815_4825_1_477

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_481 :
    Nat :=
  Nat.add ec85815_4825_1_343 ec85815_4825_1_348

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_485 :
    Nat :=
  ec85815_4825_1_0 ec85815_4825_1_481

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_492 :
    Nat :=
  Nat.add ec85815_4825_1_354 ec85815_4825_1_360

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_495 :
    Nat :=
  ec85815_4825_1_1 ec85815_4825_1_492

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_500 :
    Nat :=
  Nat.add ec85815_4825_1_372 ec85815_4825_1_373

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_502 :
    Nat :=
  Nat.add ec85815_4825_1_365 ec85815_4825_1_397

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_508 :
    Nat :=
  ec85815_4825_1_23 ec85815_4825_1_502

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_513 :
    Nat :=
  Nat.add ec85815_4825_1_359 ec85815_4825_1_416

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_516 :
    Nat :=
  Nat.add ec85815_4825_1_379 ec85815_4825_1_403

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_517 :
    Nat :=
  Nat.add ec85815_4825_1_388 ec85815_4825_1_398

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_520 :
    Nat :=
  ec85815_4825_1_1 ec85815_4825_1_513

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_522 :
    Nat :=
  Nat.add ec85815_4825_1_423 ec85815_4825_1_351

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_523 :
    Nat :=
  ec85815_4825_1_23 ec85815_4825_1_516

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_526 :
    Nat :=
  ec85815_4825_1_1 ec85815_4825_1_522

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_527 :
    Nat :=
  Nat.add ec85815_4825_1_348 ec85815_4825_1_437

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_528 :
    Nat :=
  Nat.add ec85815_4825_1_453 ec85815_4825_1_318

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_529 :
    Nat :=
  ec85815_4825_1_23 ec85815_4825_1_527

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_531 :
    Nat :=
  Nat.add ec85815_4825_1_456 ec85815_4825_1_319

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_532 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 76799)) ec85815_4825_1_528

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_533 :
    Nat :=
  Nat.add ec85815_4825_1_406 ec85815_4825_1_413

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_535 :
    Nat :=
  Nat.add ec85815_4825_1_428 ec85815_4825_1_376

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_536 :
    Nat :=
  ec85815_4825_1_23 ec85815_4825_1_531

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_539 :
    Nat :=
  Nat.add ec85815_4825_1_427 ec85815_4825_1_390

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_541 :
    Nat :=
  ec85815_4825_1_23 ec85815_4825_1_539

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_544 :
    Nat :=
  Nat.add ec85815_4825_1_418 ec85815_4825_1_421

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_547 :
    Nat :=
  Nat.add ec85815_4825_1_327 ec85815_4825_1_473

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_548 :
    Nat :=
  Nat.add ec85815_4825_1_438 ec85815_4825_1_419

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_549 :
    Nat :=
  Nat.add ec85815_4825_1_433 ec85815_4825_1_422

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_551 :
    Nat :=
  ec85815_4825_1_23 ec85815_4825_1_548

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_552 :
    Nat :=
  Nat.add ec85815_4825_1_434 ec85815_4825_1_429

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_553 :
    Nat :=
  ec85815_4825_1_23 ec85815_4825_1_552

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_554 :
    Nat :=
  Nat.add ec85815_4825_1_430 ec85815_4825_1_448

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_555 :
    Nat :=
  ec85815_4825_1_23 ec85815_4825_1_554

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_556 :
    Nat :=
  Nat.add ec85815_4825_1_439 ec85815_4825_1_445

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_557 :
    Nat :=
  Nat.add ec85815_4825_1_441 ec85815_4825_1_449

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_559 :
    Nat :=
  ec85815_4825_1_23 ec85815_4825_1_557

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_560 :
    Nat :=
  Nat.add ec85815_4825_1_457 ec85815_4825_1_455

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_561 :
    Nat :=
  Nat.add ec85815_4825_1_500 ec85815_4825_1_366

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_562 :
    Nat :=
  ec85815_4825_1_23 ec85815_4825_1_561

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_584 :
    Nat :=
  Nat.add ec85815_4825_1_517 ec85815_4825_1_382

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_585 :
    Nat :=
  ec85815_4825_1_23 ec85815_4825_1_584

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_586 :
    Nat :=
  Nat.add ec85815_4825_1_401 ec85815_4825_1_533

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_587 :
    Nat :=
  Nat.add ec85815_4825_1_404 ec85815_4825_1_535

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_588 :
    Nat :=
  Nat.add ec85815_4825_1_544 ec85815_4825_1_369

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_589 :
    Nat :=
  ec85815_4825_1_23 ec85815_4825_1_586

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_590 :
    Nat :=
  ec85815_4825_1_23 ec85815_4825_1_588

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_592 :
    Nat :=
  ec85815_4825_1_23 ec85815_4825_1_587

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_594 :
    Nat :=
  Nat.add ec85815_4825_1_474 ec85815_4825_1_495

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_598 :
    Nat :=
  Nat.add ec85815_4825_1_411 ec85815_4825_1_549

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_599 :
    Nat :=
  ec85815_4825_1_23 ec85815_4825_1_598

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_602 :
    Nat :=
  Nat.add ec85815_4825_1_476 ec85815_4825_1_526

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_606 :
    Nat :=
  Nat.add ec85815_4825_1_431 ec85815_4825_1_556

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_607 :
    Nat :=
  ec85815_4825_1_23 ec85815_4825_1_606

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_609 :
    Nat :=
  Nat.add ec85815_4825_1_480 ec85815_4825_1_547

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_610 :
    Nat :=
  Nat.add ec85815_4825_1_446 ec85815_4825_1_560

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_612 :
    Nat :=
  ec85815_4825_1_23 ec85815_4825_1_610

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_615 :
    Nat :=
  Nat.add ec85815_4825_1_532 ec85815_4825_1_536

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_618 :
    Nat :=
  Nat.add ec85815_4825_1_553 ec85815_4825_1_529

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_619 :
    Nat :=
  Nat.add ec85815_4825_1_541 ec85815_4825_1_551

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_623 :
    Nat :=
  Nat.add ec85815_4825_1_485 ec85815_4825_1_594

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_627 :
    Nat :=
  Nat.add ec85815_4825_1_592 ec85815_4825_1_523

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_633 :
    Nat :=
  Nat.add ec85815_4825_1_585 ec85815_4825_1_589

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_635 :
    Nat :=
  Nat.add ec85815_4825_1_562 ec85815_4825_1_607

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_636 :
    Nat :=
  Nat.add ec85815_4825_1_520 ec85815_4825_1_619

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_637 :
    Nat :=
  Nat.add ec85815_4825_1_559 ec85815_4825_1_612

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_639 :
    Nat :=
  Nat.add ec85815_4825_1_590 ec85815_4825_1_599

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_640 :
    Nat :=
  Nat.add ec85815_4825_1_555 ec85815_4825_1_615

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_648 :
    Nat :=
  Nat.add ec85815_4825_1_508 ec85815_4825_1_635

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_650 :
    Nat :=
  Nat.add ec85815_4825_1_609 ec85815_4825_1_623

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_658 :
    Nat :=
  Nat.add ec85815_4825_1_602 ec85815_4825_1_639

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_662 :
    Nat :=
  Nat.add ec85815_4825_1_618 ec85815_4825_1_637

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_664 :
    Nat :=
  Nat.add ec85815_4825_1_627 ec85815_4825_1_633

omit hf hc in
theorem ec85815_4825_1_670 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_4825_1_668 P f)

omit hf hc in
theorem ec85815_4825_1_672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec85815_4825_1_668 P f)

omit hf hc in
theorem ec85815_4825_1_674 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_4825_1_668 P f)

omit hf hc in
theorem ec85815_4825_1_685 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4825_1_177 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec85815_4825_1_33 ec85815_4825_1_240 (Nat.add ec85815_4825_1_102 ec85815_4825_1_132) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4825_1_177 (nat_lit 0) (ec85815_4825_1_50 ec85815_4825_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec85815_4825_1_260) (ec85815_4825_1_257 ec85815_4825_1_4 ec85815_4825_1_177 ec85815_4825_1_95 ec85815_4825_1_253) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_4825_1_260 ec85815_4825_1_102 ec85815_4825_1_132 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_4825_1_260 ec85815_4825_1_81 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_4825_1_260 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4825_1_53 (nat_lit 0) ec85815_4825_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec85815_4825_1_260) (ec85815_4825_1_254 (nat_lit 1) ec85815_4825_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec85815_4825_1_475) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec85815_4825_1_260 ec85815_4825_1_74 ec85815_4825_1_177 ec85815_4825_1_79 ec85815_4825_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_4825_1_260 ec85815_4825_1_53 ec85815_4825_1_65 (nat_lit 1000000) (ec85815_4825_1_257 (nat_lit 1) ec85815_4825_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec85815_4825_1_475)) (ec85815_4825_1_254 ec85815_4825_1_4 ec85815_4825_1_177 ec85815_4825_1_95 ec85815_4825_1_253) ec85815_4825_1_289))

omit hf hc in
theorem ec85815_4825_1_687 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4825_1_34 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4825_1_177 (ec85815_4825_1_34 P) ec85815_4825_1_685 (ec85815_4825_1_190 P)

omit hf hc in
theorem ec85815_4825_1_688 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_4825_1_177) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_34 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec85815_4825_1_177 (ec85815_4825_1_34 P) (ec85815_4825_1_190 P) ec85815_4825_1_685

omit hf hc in
theorem ec85815_4825_1_689 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_34 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_6 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_4825_1_34 P) (ec85815_4825_1_6 P) (ec85815_4825_1_11 P) (ec85815_4825_1_687 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_692 :
    Nat :=
  Nat.add ec85815_4825_1_640 ec85815_4825_1_658

omit hf hc in
theorem ec85815_4825_1_693 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)

omit hf hc in
theorem ec85815_4825_1_694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)

omit hf hc in
theorem ec85815_4825_1_695 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_292 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)

omit hf hc in
theorem ec85815_4825_1_696 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 480043216400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 480043216400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 480043216400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_292 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)

omit hf hc in
theorem ec85815_4825_1_698 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4825_1_697 P C f)

omit hf hc in
theorem ec85815_4825_1_700 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_4825_1_697 P C f)

omit hf hc in
theorem ec85815_4825_1_701 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_4825_1_697 P C f)

omit hf hc in
theorem ec85815_4825_1_706 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_4825_1_697 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_708 :
    Nat :=
  Nat.add ec85815_4825_1_636 ec85815_4825_1_662

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_712 :
    Nat :=
  Nat.add ec85815_4825_1_648 ec85815_4825_1_664

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_715 :
    Nat :=
  Nat.add ec85815_4825_1_650 ec85815_4825_1_708

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_722 :
    Nat :=
  Nat.add ec85815_4825_1_692 ec85815_4825_1_712

omit hf hc in
theorem ec85815_4825_1_726 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_286 (ec85815_4825_1_690 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_286 ec85815_4825_1_30 (ec85815_4825_1_690 P C f) (ec85815_4825_1_693 P C f)

omit hf hc in
theorem ec85815_4825_1_729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_280 (ec85815_4825_1_686 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_280 ec85815_4825_1_26 (ec85815_4825_1_686 P C f) (ec85815_4825_1_726 P C f)

omit hf hc in
theorem ec85815_4825_1_735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_275 (ec85815_4825_1_684 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_275 (ec85815_4825_1_137 f) (ec85815_4825_1_684 P C f) (ec85815_4825_1_729 P C f)

omit hf hc in
theorem ec85815_4825_1_751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_267 (ec85815_4825_1_683 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_267 ec85815_4825_1_27 (ec85815_4825_1_683 P C f) (ec85815_4825_1_735 P C f)

omit hf hc in
theorem ec85815_4825_1_764 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_264 (ec85815_4825_1_680 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_264 (ec85815_4825_1_161 f) (ec85815_4825_1_680 P C f) (ec85815_4825_1_751 P C f)

omit hf hc in
theorem ec85815_4825_1_778 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_251 (ec85815_4825_1_679 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_251 (ec85815_4825_1_56 P) (ec85815_4825_1_679 P C f) (ec85815_4825_1_764 P C f)

omit hf hc in
theorem ec85815_4825_1_794 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_246 (ec85815_4825_1_678 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_246 (ec85815_4825_1_139 f) (ec85815_4825_1_678 P C f) (ec85815_4825_1_778 P C f)

omit hf hc in
theorem ec85815_4825_1_810 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_244 (ec85815_4825_1_659 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_244 (ec85815_4825_1_261 f) (ec85815_4825_1_659 P C f) (ec85815_4825_1_794 P C f)

omit hf hc in
theorem ec85815_4825_1_811 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (ec85815_4825_1_261 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_292 ec85815_4825_1_244) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_696 P C f ec85815_4825_1_244 (ec85815_4825_1_261 f) (ec85815_4825_1_659 P C f) (ec85815_4825_1_794 P C f)

omit hf hc in
theorem ec85815_4825_1_827 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (ec85815_4825_1_77 P C) ec85815_4825_1_376 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_261 f) (ec85815_4825_1_77 P C)) (Nat.add ec85815_4825_1_428 ec85815_4825_1_376) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_701 P C f (ec85815_4825_1_261 f) (ec85815_4825_1_77 P C) ec85815_4825_1_428 ec85815_4825_1_376 (ec85815_4825_1_811 P C f)

omit hf hc in
theorem ec85815_4825_1_833 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_237 (ec85815_4825_1_656 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_237 (ec85815_4825_1_14 f) (ec85815_4825_1_656 P C f) (ec85815_4825_1_810 P C f)

omit hf hc in
theorem ec85815_4825_1_861 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_235 (ec85815_4825_1_655 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_235 (ec85815_4825_1_29 P) (ec85815_4825_1_655 P C f) (ec85815_4825_1_833 P C f)

omit hf hc in
theorem ec85815_4825_1_884 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_229 (ec85815_4825_1_652 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_229 (ec85815_4825_1_85 P) (ec85815_4825_1_652 P C f) (ec85815_4825_1_861 P C f)

omit hf hc in
theorem ec85815_4825_1_906 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (ec85815_4825_1_142 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_292 ec85815_4825_1_225) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_696 P C f ec85815_4825_1_225 (ec85815_4825_1_142 P) (ec85815_4825_1_647 P C f) (ec85815_4825_1_884 P C f)

omit hf hc in
theorem ec85815_4825_1_908 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_225 (ec85815_4825_1_647 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_225 (ec85815_4825_1_142 P) (ec85815_4825_1_647 P C f) (ec85815_4825_1_884 P C f)

omit hf hc in
theorem ec85815_4825_1_915 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec85815_4825_1_142 P)) (Nat.mul (nat_lit 16) ec85815_4825_1_415) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_706 P C f (ec85815_4825_1_142 P) ec85815_4825_1_415 (nat_lit 16) (ec85815_4825_1_906 P C f)

omit hf hc in
theorem ec85815_4825_1_918 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_218 (ec85815_4825_1_643 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_218 (ec85815_4825_1_197 P f) (ec85815_4825_1_643 P C f) (ec85815_4825_1_908 P C f)

omit hf hc in
theorem ec85815_4825_1_928 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_301 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_292 ec85815_4825_1_211) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_695 P C f ec85815_4825_1_211 (ec85815_4825_1_301 P C f) (ec85815_4825_1_638 P C f) (ec85815_4825_1_918 P C f)

omit hf hc in
theorem ec85815_4825_1_930 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_211 (ec85815_4825_1_638 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_211 (ec85815_4825_1_301 P C f) (ec85815_4825_1_638 P C f) (ec85815_4825_1_918 P C f)

omit hf hc in
theorem ec85815_4825_1_940 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_261 f) (ec85815_4825_1_77 P C)) ec85815_4825_1_535 → @Eq.{1} Real (ec85815_4825_1_301 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_261 f) (ec85815_4825_1_77 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_404 ec85815_4825_1_535) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_700 P C f (ec85815_4825_1_301 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_261 f) (ec85815_4825_1_77 P C)) ec85815_4825_1_404 ec85815_4825_1_535 (ec85815_4825_1_928 P C f)

omit hf hc in
theorem ec85815_4825_1_942 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_196 (ec85815_4825_1_625 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_196 (ec85815_4825_1_417 P C f) (ec85815_4825_1_625 P C f) (ec85815_4825_1_930 P C f)

omit hf hc in
theorem ec85815_4825_1_943 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (ec85815_4825_1_417 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_292 ec85815_4825_1_196) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_696 P C f ec85815_4825_1_196 (ec85815_4825_1_417 P C f) (ec85815_4825_1_625 P C f) (ec85815_4825_1_930 P C f)

omit hf hc in
theorem ec85815_4825_1_951 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_182 (ec85815_4825_1_621 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_182 (ec85815_4825_1_61 P C) (ec85815_4825_1_621 P C f) (ec85815_4825_1_942 P C f)

omit hf hc in
theorem ec85815_4825_1_954 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_6 P)) (ec85815_4825_1_295 ec85815_4825_1_94) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 480043216400) ec85815_4825_1_292 (Nat.add (Nat.add ec85815_4825_1_715 ec85815_4825_1_722) (Nat.mul (Nat.succ n) (Nat.add (ec85815_4825_1_295 ec85815_4825_1_94) (Nat.mul (nat_lit 16) ec85815_4825_1_415))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (Nat.add ec85815_4825_1_715 ec85815_4825_1_722) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec85815_4825_1_142 P)) (ec85815_4825_1_6 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) (Nat.add ec85815_4825_1_715 ec85815_4825_1_722) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec85815_4825_1_142 P)) (ec85815_4825_1_6 P) (Nat.mul (nat_lit 16) ec85815_4825_1_415) (ec85815_4825_1_295 ec85815_4825_1_94) (ec85815_4825_1_915 P C f)

omit hf hc in
theorem ec85815_4825_1_956 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_175 (ec85815_4825_1_616 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_175 (ec85815_4825_1_138 f) (ec85815_4825_1_616 P C f) (ec85815_4825_1_951 P C f)

omit hf hc in
theorem ec85815_4825_1_964 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_167 (ec85815_4825_1_601 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_167 (ec85815_4825_1_213 P C f) (ec85815_4825_1_601 P C) (ec85815_4825_1_956 P C f)

omit hf hc in
theorem ec85815_4825_1_965 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_213 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_292 ec85815_4825_1_167) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_695 P C f ec85815_4825_1_167 (ec85815_4825_1_213 P C f) (ec85815_4825_1_601 P C) (ec85815_4825_1_956 P C f)

omit hf hc in
theorem ec85815_4825_1_968 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (ec85815_4825_1_417 P C f) ec85815_4825_1_403 → @LT.lt.{0} Real Real.instLT (ec85815_4825_1_213 P C f) (ec85815_4825_1_417 P C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_379 ec85815_4825_1_403) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_698 P C f (ec85815_4825_1_213 P C f) (ec85815_4825_1_417 P C f) ec85815_4825_1_379 ec85815_4825_1_403 (ec85815_4825_1_965 P C f)

omit hf hc in
theorem ec85815_4825_1_969 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (ec85815_4825_1_77 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_292 ec85815_4825_1_146) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_696 P C f ec85815_4825_1_146 (ec85815_4825_1_77 P C) (ec85815_4825_1_593 P C) (ec85815_4825_1_964 P C f)

omit hf hc in
theorem ec85815_4825_1_970 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_146 (ec85815_4825_1_593 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_146 (ec85815_4825_1_77 P C) (ec85815_4825_1_593 P C) (ec85815_4825_1_964 P C f)

omit hf hc in
theorem ec85815_4825_1_975 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_135 (ec85815_4825_1_565 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_135 (ec85815_4825_1_123 P) (ec85815_4825_1_565 P C) (ec85815_4825_1_970 P C f)

omit hf hc in
theorem ec85815_4825_1_982 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_120 (ec85815_4825_1_543 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_120 (ec85815_4825_1_210 P C) (ec85815_4825_1_543 P) (ec85815_4825_1_975 P C f)

omit hf hc in
theorem ec85815_4825_1_993 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_116 (ec85815_4825_1_496 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_116 (ec85815_4825_1_162 P) (ec85815_4825_1_496 P) (ec85815_4825_1_982 P C f)

omit hf hc in
theorem ec85815_4825_1_999 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_109 (ec85815_4825_1_450 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_109 (ec85815_4825_1_180 P) (ec85815_4825_1_450 P) (ec85815_4825_1_993 P C f)

omit hf hc in
theorem ec85815_4825_1_1006 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_6 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_292 ec85815_4825_1_94) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_695 P C f ec85815_4825_1_94 (ec85815_4825_1_6 P) (ec85815_4825_1_420 P) (ec85815_4825_1_999 P C f)

omit hf hc in
theorem ec85815_4825_1_1070 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_261 f) (ec85815_4825_1_77 P C)) (Nat.add ec85815_4825_1_428 ec85815_4825_1_376) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_827 P C f (ec85815_4825_1_969 P C f)

omit hf hc in
theorem ec85815_4825_1_1089 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LT.lt.{0} Real Real.instLT (ec85815_4825_1_213 P C f) (ec85815_4825_1_417 P C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_379 ec85815_4825_1_403) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_968 P C f (ec85815_4825_1_943 P C f)

omit hf hc in
theorem ec85815_4825_1_1105 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 480043216400) ec85815_4825_1_292 (Nat.add (Nat.add ec85815_4825_1_715 ec85815_4825_1_722) (Nat.mul (Nat.succ n) (Nat.add (ec85815_4825_1_295 ec85815_4825_1_94) (Nat.mul (nat_lit 16) ec85815_4825_1_415))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (Nat.add ec85815_4825_1_715 ec85815_4825_1_722) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec85815_4825_1_142 P)) (ec85815_4825_1_6 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_954 P C f (ec85815_4825_1_1006 P C f)

omit hf hc in
theorem ec85815_4825_1_1106 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 480043216400) ec85815_4825_1_292 (Nat.add (Nat.add ec85815_4825_1_715 ec85815_4825_1_722) (Nat.mul (Nat.succ (nat_lit 145599)) (Nat.add (ec85815_4825_1_295 ec85815_4825_1_94) (Nat.mul (nat_lit 16) ec85815_4825_1_415))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (Nat.add ec85815_4825_1_715 ec85815_4825_1_722) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec85815_4825_1_142 P)) (ec85815_4825_1_6 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1105 P C f (nat_lit 145599)

omit hf hc in
theorem ec85815_4825_1_1107 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (Nat.add ec85815_4825_1_715 ec85815_4825_1_722) s → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec85815_4825_1_142 P)) (ec85815_4825_1_6 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1106 P C f (@Eq.refl.{1} Bool Bool.true)

omit hf hc in
theorem ec85815_4825_1_1108 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (Nat.add ec85815_4825_1_715 ec85815_4825_1_722) Bool.true → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec85815_4825_1_142 P)) (ec85815_4825_1_6 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1107 P C f Bool.true

omit hf hc in
theorem ec85815_4825_1_1119 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_4825_1_301 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4825_1_261 f) (ec85815_4825_1_77 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_404 ec85815_4825_1_535) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_940 P C f (ec85815_4825_1_1070 P C f)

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
@[reducible] noncomputable def ec27420_3653_1_134 :
    Nat :=
  ec27420_3653_1_93 ec27420_3653_1_49

omit hy in
@[reducible] noncomputable def ec27420_3653_1_145 :
    Nat :=
  ec27420_3653_1_93 ec27420_3653_1_66

omit hy in
@[reducible] noncomputable def ec27420_3653_1_146 :
    Nat :=
  ec27420_3653_1_93 ec27420_3653_1_70

omit hy in
@[reducible] noncomputable def ec27420_3653_1_152 :
    Nat :=
  ec27420_3653_1_93 ec27420_3653_1_75

omit hy in
@[reducible] noncomputable def ec27420_3653_1_157 :
    Nat :=
  ec27420_3653_1_93 ec27420_3653_1_84

omit hy in
@[reducible] noncomputable def ec27420_3653_1_179 :
    Nat :=
  Nat.add ec27420_3653_1_143 ec27420_3653_1_134

omit hy in
@[reducible] noncomputable def ec27420_3653_1_180 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 327679)) ec27420_3653_1_179

omit hy in
@[reducible] noncomputable def ec27420_3653_1_190 :
    Nat :=
  Nat.add ec27420_3653_1_154 ec27420_3653_1_145

omit hy in
@[reducible] noncomputable def ec27420_3653_1_191 :
    Nat :=
  Nat.add ec27420_3653_1_152 ec27420_3653_1_146

omit hy in
@[reducible] noncomputable def ec27420_3653_1_204 :
    Nat :=
  Nat.add ec27420_3653_1_151 ec27420_3653_1_191

omit hy in
@[reducible] noncomputable def ec27420_3653_1_209 :
    Nat :=
  Nat.add ec27420_3653_1_180 ec27420_3653_1_190

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


