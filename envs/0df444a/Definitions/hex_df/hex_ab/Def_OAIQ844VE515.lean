-- Prove2me | Definitions.hex_df.hex_ab.Def_OAIQ844VE515
-- name    : OAIQ844VE515
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T03:40:32.352737+00:00
-- url     : https://prove2.me/theorems/dfab0b18-b8de-547a-b47a-2142ee86f841
-- title:
--   Definitions bundle OAIQ844VE515 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 109 declarations of OpenAI's Lean: 3 definitions and 106 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_660`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_681`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_711`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE505`, `OAIQ844VE506`, `OAIQ844VE507` and `OAIQ844VE508` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE519`.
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
import Definitions.hex_f8.hex_43.Def_OAIQ844VE505
import Definitions.hex_a0.hex_09.Def_OAIQ844VE506
import Definitions.hex_fa.hex_3a.Def_OAIQ844VE507
import Definitions.hex_e1.hex_c3.Def_OAIQ844VE508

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
theorem ec85815_4825_1_352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero f :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_350 P f hf.1

omit hf hc in
theorem ec85815_4825_1_435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_4825_1_125 f)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ (ec85815_4825_1_143 f).2.1 ((ec85815_4825_1_101 f).1 (ec85815_4825_1_352 P f hf))

omit hf hc in
theorem ec85815_4825_1_519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_157 P f (ec85815_4825_1_103 f (ec85815_4825_1_352 P f hf)) (ec85815_4825_1_326 P)

omit hf hc in
theorem ec85815_4825_1_605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_126 f) (ec85815_4825_1_49 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ (ec85815_4825_1_176 P C f).1 ((ec85815_4825_1_100 f).1 (ec85815_4825_1_352 P f hf)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4825_1_194 P C) (ec85815_4825_1_49 P C) (ec85815_4825_1_514 P C) (ec85815_4825_1_15 P C))

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_660 :
    Nat :=
  Nat.add ec85815_4825_1_624 ec85815_4825_1_629

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_681 :
    Nat :=
  Nat.add ec85815_4825_1_632 ec85815_4825_1_641

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_711 :
    Nat :=
  Nat.add ec85815_4825_1_649 ec85815_4825_1_660

omit hf hc in
theorem ec85815_4825_1_718 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_248 f) (ec85815_4825_1_59 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ (ec85815_4825_1_277 P C f).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4004) ec85815_4825_1_40 (ec85815_4825_1_368 f) (Nat.add ec85815_4825_1_114 ec85815_4825_1_133) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4825_1_250 f) (nat_lit 0) (ec85815_4825_1_52 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_4825_1_387 f)) (ec85815_4825_1_394 f (nat_lit 1) (ec85815_4825_1_250 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec85815_4825_1_566 f)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4825_1_387 f) ec85815_4825_1_114 ec85815_4825_1_133 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_4825_1_387 f) ec85815_4825_1_91 Bool.true (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4825_1_387 f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4825_1_145 f) (nat_lit 0) ec85815_4825_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4825_1_387 f)) (ec85815_4825_1_389 f ec85815_4825_1_20 (ec85815_4825_1_145 f) (ec85815_4825_1_271 f) (ec85815_4825_1_393 f)) (ec85815_4825_1_435 P f hf))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_4825_1_387 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec85815_4825_1_145 f)) (ec85815_4825_1_250 f) ec85815_4825_1_97 ec85815_4825_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_4825_1_387 f) (ec85815_4825_1_145 f) ec85815_4825_1_82 (nat_lit 1000) (ec85815_4825_1_394 f ec85815_4825_1_20 (ec85815_4825_1_145 f) (ec85815_4825_1_271 f) (ec85815_4825_1_393 f))) (ec85815_4825_1_389 f (nat_lit 1) (ec85815_4825_1_250 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec85815_4825_1_566 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_4825_1_250 f) (ec85815_4825_1_145 f) Bool.false (nat_lit 1000) (nat_lit 0) (ec85815_4825_1_247 f))))) (ec85815_4825_1_305 P C)

omit hf hc in
theorem ec85815_4825_1_851 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_4825_1_14 f))) (Nat.mul (nat_lit 4) ec85815_4825_1_423) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_710 P C f (nat_lit 4) (ec85815_4825_1_834 P C f)

omit hf hc in
theorem ec85815_4825_1_853 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (ec85815_4825_1_180 P) ec85815_4825_1_351 → @LE.le.{0} Real Real.instLE (ec85815_4825_1_14 f) (ec85815_4825_1_180 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_423 ec85815_4825_1_351) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_704 P C f (ec85815_4825_1_14 f) (ec85815_4825_1_180 P) ec85815_4825_1_423 ec85815_4825_1_351 (ec85815_4825_1_834 P C f)

omit hf hc in
theorem ec85815_4825_1_868 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (ec85815_4825_1_138 f) ec85815_4825_1_390 → @Eq.{1} Real (ec85815_4825_1_138 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_4825_1_14 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_427 ec85815_4825_1_390) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_707 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_4825_1_14 f)) (ec85815_4825_1_138 f) ec85815_4825_1_427 ec85815_4825_1_390 (ec85815_4825_1_851 P C f)

omit hf hc in
theorem ec85815_4825_1_1011 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_431 ec85815_4825_1_556) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_1010 P C f ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec85815_4825_1_250 f) (ec85815_4825_1_145 f) Bool.false (nat_lit 1000) (nat_lit 1) (ec85815_4825_1_247 f) (@Eq.refl.{1} Bool Bool.true)).1 (ec85815_4825_1_435 P f hf))

omit hf hc in
theorem ec85815_4825_1_1015 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (ec85815_4825_1_34 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_292 ec85815_4825_1_78) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_696 P C f ec85815_4825_1_78 (ec85815_4825_1_34 P) ec85815_4825_1_378 (ec85815_4825_1_1008 P C f)

omit hf hc in
theorem ec85815_4825_1_1019 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.mul (Nat.succ (nat_lit 25599)) ec85815_4825_1_606) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_705 P C f ec85815_4825_1_606 Bool.false (nat_lit 25599) (ec85815_4825_1_1011 P C f hf)

omit hf hc in
theorem ec85815_4825_1_1025 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4825_1_177) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_292 ec85815_4825_1_64) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_695 P C f ec85815_4825_1_64 ec85815_4825_1_177 ec85815_4825_1_256 (ec85815_4825_1_1017 P C f)

omit hf hc in
theorem ec85815_4825_1_1033 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (ec85815_4825_1_34 P) ec85815_4825_1_341 → @LE.le.{0} Real Real.instLE ec85815_4825_1_177 (ec85815_4825_1_34 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_334 ec85815_4825_1_341) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_704 P C f ec85815_4825_1_177 (ec85815_4825_1_34 P) ec85815_4825_1_334 ec85815_4825_1_341 (ec85815_4825_1_1025 P C f)

omit hf hc in
theorem ec85815_4825_1_1037 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) ec85815_4825_1_28 ec85815_4825_1_265 → @Eq.{1} Real ec85815_4825_1_28 ec85815_4825_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_451 ec85815_4825_1_265) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_674 P f ec85815_4825_1_96 ec85815_4825_1_28 ec85815_4825_1_451 ec85815_4825_1_265 (ec85815_4825_1_1029 P f)

omit hf hc in
theorem ec85815_4825_1_1041 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f) ec85815_4825_1_8 ec85815_4825_1_92 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_694 P C f ec85815_4825_1_8 ec85815_4825_1_32 ec85815_4825_1_92 (ec85815_4825_1_1032 P C f)

omit hf hc in
theorem ec85815_4825_1_1042 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4825_1_32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_292 ec85815_4825_1_8) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_695 P C f ec85815_4825_1_8 ec85815_4825_1_32 ec85815_4825_1_92 (ec85815_4825_1_1032 P C f)

omit hf hc in
theorem ec85815_4825_1_1043 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec85815_4825_1_149) (Nat.mul (nat_lit 595) ec85815_4825_1_318) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_706 P C f ec85815_4825_1_149 ec85815_4825_1_318 (nat_lit 595) (ec85815_4825_1_1030 P C f)

omit hf hc in
theorem ec85815_4825_1_1047 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) ec85815_4825_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_292 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_696 P C f (nat_lit 1) ec85815_4825_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 480043216400)) (ec85815_4825_1_1041 P C f)

omit hf hc in
theorem ec85815_4825_1_1050 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_4825_1_32)) (Nat.mul (nat_lit 256) ec85815_4825_1_314) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_702 P C f ec85815_4825_1_32 ec85815_4825_1_314 (nat_lit 256) (ec85815_4825_1_1042 P C f)

omit hf hc in
theorem ec85815_4825_1_1055 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec85815_4825_1_149) ec85815_4825_1_330 → @LE.le.{0} Real Real.instLE ec85815_4825_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec85815_4825_1_149) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_316 ec85815_4825_1_330) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_704 P C f ec85815_4825_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec85815_4825_1_149) ec85815_4825_1_316 ec85815_4825_1_330 (ec85815_4825_1_1050 P C f)

omit hf hc in
theorem ec85815_4825_1_1058 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4825_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add (nat_lit 0) ec85815_4825_1_299) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_698 P C f OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4825_1_53 (nat_lit 0) ec85815_4825_1_299 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4825_1_697 P C f)) (ec85815_4825_1_1047 P C f)

omit hf hc in
theorem ec85815_4825_1_1071 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_4825_1_138 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_4825_1_14 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_427 ec85815_4825_1_390) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_868 P C f (ec85815_4825_1_957 P C f)

omit hf hc in
theorem ec85815_4825_1_1072 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_427 ec85815_4825_1_390) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1071 P C f (ec85815_4825_1_100 f).2.1

omit hf hc in
theorem ec85815_4825_1_1076 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.mul (Nat.succ (nat_lit 25599)) ec85815_4825_1_539) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_705 P C f ec85815_4825_1_539 Bool.false (nat_lit 25599) (ec85815_4825_1_1072 P C f)

omit hf hc in
theorem ec85815_4825_1_1078 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) ec85815_4825_1_551 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_541 ec85815_4825_1_551) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_699 P C f ec85815_4825_1_541 ec85815_4825_1_551 Bool.false Bool.false (ec85815_4825_1_1076 P C f)

omit hf hc in
theorem ec85815_4825_1_1082 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LE.le.{0} Real Real.instLE (ec85815_4825_1_14 f) (ec85815_4825_1_180 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_423 ec85815_4825_1_351) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_853 P C f (ec85815_4825_1_997 P C f)

omit hf hc in
theorem ec85815_4825_1_1083 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_423 ec85815_4825_1_351) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_1082 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false f (ec85815_4825_1_168 P) hf.2 (ec85815_4825_1_352 P f hf))

omit hf hc in
theorem ec85815_4825_1_1084 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.mul (Nat.succ (nat_lit 2329599)) ec85815_4825_1_522) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_705 P C f ec85815_4825_1_522 Bool.false (nat_lit 2329599) (ec85815_4825_1_1083 P C f hf)

omit hf hc in
theorem ec85815_4825_1_1093 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_4825_1_197 P f) (ec85815_4825_1_174 P f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_411 ec85815_4825_1_549) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_924 P C f (ec85815_4825_1_987 P C f)

omit hf hc in
theorem ec85815_4825_1_1094 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_411 ec85815_4825_1_549) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_1093 P C f (ec85815_4825_1_189 P f (ec85815_4825_1_519 P f hf))

omit hf hc in
theorem ec85815_4825_1_1097 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.mul (Nat.succ (nat_lit 25599)) ec85815_4825_1_598) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_705 P C f ec85815_4825_1_598 Bool.false (nat_lit 25599) (ec85815_4825_1_1094 P C f hf)

omit hf hc in
theorem ec85815_4825_1_1099 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real ec85815_4825_1_28 ec85815_4825_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_451 ec85815_4825_1_265) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_1037 P f (ec85815_4825_1_887 P f)

omit hf hc in
theorem ec85815_4825_1_1100 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_451 ec85815_4825_1_265) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_1099 P f ec85815_4825_1_106

omit hf hc in
theorem ec85815_4825_1_1118 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_544 ec85815_4825_1_369) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1117 P C f ((ec85815_4825_1_93 P).2.2.2.2.2.2.2.2.2.2.1 (ec85815_4825_1_391 P))

omit hf hc in
theorem ec85815_4825_1_1120 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.mul (Nat.succ (nat_lit 25599)) ec85815_4825_1_588) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_705 P C f ec85815_4825_1_588 Bool.false (nat_lit 25599) (ec85815_4825_1_1118 P C f)

omit hf hc in
theorem ec85815_4825_1_1121 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_404 ec85815_4825_1_535) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_1119 P C f ((ec85815_4825_1_277 P C f).2.2.2.2.2.2.2.2.2.2.1 (ec85815_4825_1_718 P C f hf))

omit hf hc in
theorem ec85815_4825_1_1125 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) ec85815_4825_1_599 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_590 ec85815_4825_1_599) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_699 P C f ec85815_4825_1_590 ec85815_4825_1_599 Bool.false Bool.false (ec85815_4825_1_1120 P C f)

omit hf hc in
theorem ec85815_4825_1_1127 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.mul (Nat.succ (nat_lit 25599)) ec85815_4825_1_587) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_705 P C f ec85815_4825_1_587 Bool.false (nat_lit 25599) (ec85815_4825_1_1121 P C f hf)

omit hf hc in
theorem ec85815_4825_1_1130 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LE.le.{0} Real Real.instLE ec85815_4825_1_177 (ec85815_4825_1_34 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_334 ec85815_4825_1_341) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1033 P C f (ec85815_4825_1_1015 P C f)

omit hf hc in
theorem ec85815_4825_1_1131 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_334 ec85815_4825_1_341) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1130 P C f (ec85815_4825_1_190 P)

omit hf hc in
theorem ec85815_4825_1_1132 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) ec85815_4825_1_523 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_592 ec85815_4825_1_523) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_699 P C f ec85815_4825_1_592 ec85815_4825_1_523 Bool.false Bool.true (ec85815_4825_1_1127 P C f hf)

omit hf hc in
theorem ec85815_4825_1_1134 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_401 ec85815_4825_1_533) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_1126 P C f ((ec85815_4825_1_399 P C f).2.2.2.2.2.2.2.2.2.2.1 ((ec85815_4825_1_399 P C f).1 (ec85815_4825_1_718 P C f hf) (ec85815_4825_1_519 P f hf)))

omit hf hc in
theorem ec85815_4825_1_1136 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.mul (Nat.succ (nat_lit 119999)) ec85815_4825_1_477) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_705 P C f ec85815_4825_1_477 Bool.false (nat_lit 119999) (ec85815_4825_1_1131 P C f)

omit hf hc in
theorem ec85815_4825_1_1137 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.mul (Nat.succ (nat_lit 25599)) ec85815_4825_1_586) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_705 P C f ec85815_4825_1_586 Bool.false (nat_lit 25599) (ec85815_4825_1_1134 P C f hf)

omit hf hc in
theorem ec85815_4825_1_1138 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) ec85815_4825_1_547 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_480 ec85815_4825_1_547) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_699 P C f ec85815_4825_1_480 ec85815_4825_1_547 Bool.false Bool.true (ec85815_4825_1_1136 P C f)

omit hf hc in
theorem ec85815_4825_1_1142 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LE.le.{0} Real Real.instLE ec85815_4825_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec85815_4825_1_149) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_316 ec85815_4825_1_330) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1055 P C f (ec85815_4825_1_1043 P C f)

omit hf hc in
theorem ec85815_4825_1_1143 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_316 ec85815_4825_1_330) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1142 P C f ec85815_4825_1_104.2

omit hf hc in
theorem ec85815_4825_1_1148 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_541 ec85815_4825_1_551) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1078 P C f (ec85815_4825_1_995 P C f)

omit hf hc in
theorem ec85815_4825_1_1149 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.mul (Nat.succ (nat_lit 299)) ec85815_4825_1_471) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_705 P C f ec85815_4825_1_471 Bool.false (nat_lit 299) (ec85815_4825_1_1143 P C f)

omit hf hc in
theorem ec85815_4825_1_1153 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) ec85815_4825_1_526 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_476 ec85815_4825_1_526) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_699 P C f ec85815_4825_1_476 ec85815_4825_1_526 Bool.false Bool.false (ec85815_4825_1_1149 P C f)

omit hf hc in
theorem ec85815_4825_1_1159 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_517 ec85815_4825_1_382) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_1158 P C f ((ec85815_4825_1_176 P C f).2.2.2.2.2.2.2.2.2.2.1 (ec85815_4825_1_605 P C f hf))

omit hf hc in
theorem ec85815_4825_1_1162 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.mul (Nat.succ (nat_lit 25599)) ec85815_4825_1_584) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_705 P C f ec85815_4825_1_584 Bool.false (nat_lit 25599) (ec85815_4825_1_1159 P C f hf)

omit hf hc in
theorem ec85815_4825_1_1163 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) ec85815_4825_1_589 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_585 ec85815_4825_1_589) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_699 P C f ec85815_4825_1_585 ec85815_4825_1_589 Bool.false Bool.false (ec85815_4825_1_1162 P C f hf)

omit hf hc in
theorem ec85815_4825_1_1177 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_590 ec85815_4825_1_599) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_1125 P C f (ec85815_4825_1_1097 P C f hf)

omit hf hc in
theorem ec85815_4825_1_1178 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_562 ec85815_4825_1_607) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_1169 P C f (ec85815_4825_1_1019 P C f hf)

omit hf hc in
theorem ec85815_4825_1_1179 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_476 ec85815_4825_1_526) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_1153 P C f (ec85815_4825_1_1084 P C f hf)

omit hf hc in
theorem ec85815_4825_1_1180 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) ec85815_4825_1_639 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_602 ec85815_4825_1_639) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_699 P C f ec85815_4825_1_602 ec85815_4825_1_639 Bool.false Bool.false (ec85815_4825_1_1179 P C f hf)

omit hf hc in
theorem ec85815_4825_1_1181 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_520 ec85815_4825_1_619) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1098 P C f (ec85815_4825_1_1148 P C f)

omit hf hc in
theorem ec85815_4825_1_1182 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) ec85815_4825_1_662 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_636 ec85815_4825_1_662) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_699 P C f ec85815_4825_1_636 ec85815_4825_1_662 Bool.false Bool.false (ec85815_4825_1_1181 P C f)

omit hf hc in
theorem ec85815_4825_1_1185 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_585 ec85815_4825_1_589) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_1163 P C f hf (ec85815_4825_1_1137 P C f hf)

omit hf hc in
theorem ec85815_4825_1_1187 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_508 ec85815_4825_1_635) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_1110 P C f (ec85815_4825_1_1178 P C f hf)

omit hf hc in
theorem ec85815_4825_1_1188 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) ec85815_4825_1_664 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_648 ec85815_4825_1_664) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_699 P C f ec85815_4825_1_648 ec85815_4825_1_664 Bool.false Bool.true (ec85815_4825_1_1187 P C f hf)

omit hf hc in
theorem ec85815_4825_1_1194 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_636 ec85815_4825_1_662) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1182 P C f (ec85815_4825_1_1175 P C f)

omit hf hc in
theorem ec85815_4825_1_1195 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_602 ec85815_4825_1_639) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_1180 P C f hf (ec85815_4825_1_1177 P C f hf)

omit hf hc in
theorem ec85815_4825_1_1196 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_640 ec85815_4825_1_658) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_1174 P C f (ec85815_4825_1_1195 P C f hf)

omit hf hc in
theorem ec85815_4825_1_1197 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) ec85815_4825_1_712 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_692 ec85815_4825_1_712) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_699 P C f ec85815_4825_1_692 ec85815_4825_1_712 Bool.false Bool.true (ec85815_4825_1_1196 P C f hf)

omit hf hc in
theorem ec85815_5235_1_292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) ec85815_5235_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_94 ec85815_5235_1_75) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_251 P m i ec85815_5235_1_75 ec85815_5235_1_11 (ec85815_5235_1_232 P m i) (ec85815_5235_1_283 P m i)

omit hf hc in
theorem ec85815_5235_1_294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_5235_1_11) (Nat.mul (nat_lit 256) ec85815_5235_1_144) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_256 P m i ec85815_5235_1_11 ec85815_5235_1_144 (nat_lit 256) (ec85815_5235_1_292 P m i)

omit hf hc in
theorem ec85815_5235_1_313 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5235_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_94 ec85815_5235_1_61) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_250 P m i ec85815_5235_1_61 ec85815_5235_1_15 (ec85815_5235_1_219 P m i) (ec85815_5235_1_306 P m i)

omit hf hc in
theorem ec85815_5235_1_318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) ec85815_5235_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_94 ec85815_5235_1_57) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_251 P m i ec85815_5235_1_57 ec85815_5235_1_14 (ec85815_5235_1_217 P m i) (ec85815_5235_1_312 P m i)

omit hf hc in
theorem ec85815_5235_1_319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5235_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_94 ec85815_5235_1_57) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_250 P m i ec85815_5235_1_57 ec85815_5235_1_14 (ec85815_5235_1_217 P m i) (ec85815_5235_1_312 P m i)

omit hf hc in
theorem ec85815_5235_1_320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_5235_1_14)) (Nat.mul (nat_lit 6) ec85815_5235_1_132) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_259 P m i ec85815_5235_1_14 ec85815_5235_1_132 (nat_lit 6) (ec85815_5235_1_319 P m i)

omit hf hc in
theorem ec85815_5235_1_324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5235_1_15) ec85815_5235_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5235_1_29 ec85815_5235_1_15)) (Nat.add ec85815_5235_1_133 ec85815_5235_1_134) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_254 P m i ec85815_5235_1_29 ec85815_5235_1_15 ec85815_5235_1_133 ec85815_5235_1_134 (ec85815_5235_1_320 P m i)

omit hf hc in
theorem ec85815_5235_1_330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5235_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_94 ec85815_5235_1_48) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_250 P m i ec85815_5235_1_48 ec85815_5235_1_17 (ec85815_5235_1_193 P m) (ec85815_5235_1_327 P m i)

omit hf hc in
theorem ec85815_5235_1_331 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) ec85815_5235_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_94 ec85815_5235_1_48) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_251 P m i ec85815_5235_1_48 ec85815_5235_1_17 (ec85815_5235_1_193 P m) (ec85815_5235_1_327 P m i)

omit hf hc in
theorem ec85815_5235_1_336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) ec85815_5235_1_65 ec85815_5235_1_105 → @Eq.{1} Real ec85815_5235_1_65 ec85815_5235_1_17 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_122 ec85815_5235_1_105) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_262 P m i ec85815_5235_1_17 ec85815_5235_1_65 ec85815_5235_1_122 ec85815_5235_1_105 (ec85815_5235_1_330 P m i)

omit hf hc in
theorem ec85815_5235_1_355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5235_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_94 ec85815_5235_1_32) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_250 P m i ec85815_5235_1_32 ec85815_5235_1_56 (ec85815_5235_1_114 P) (ec85815_5235_1_349 P m i)

omit hf hc in
theorem ec85815_5235_1_364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (ec85815_5235_1_34 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_94 ec85815_5235_1_19) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_251 P m i ec85815_5235_1_19 (ec85815_5235_1_34 P) ec85815_5235_1_92 (ec85815_5235_1_357 P m i)

omit hf hc in
theorem ec85815_5235_1_365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_5235_1_56)) (Nat.mul (nat_lit 594) ec85815_5235_1_111) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_259 P m i ec85815_5235_1_56 ec85815_5235_1_111 (nat_lit 594) (ec85815_5235_1_355 P m i)

omit hf hc in
theorem ec85815_5235_1_367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) ec85815_5235_1_14 ec85815_5235_1_131 → @Eq.{1} Real ec85815_5235_1_14 ec85815_5235_1_56 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_111 ec85815_5235_1_131) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_262 P m i ec85815_5235_1_56 ec85815_5235_1_14 ec85815_5235_1_111 ec85815_5235_1_131 (ec85815_5235_1_355 P m i)

omit hf hc in
theorem ec85815_5235_1_368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5235_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_94 ec85815_5235_1_4) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_250 P m i ec85815_5235_1_4 ec85815_5235_1_65 ec85815_5235_1_44 (ec85815_5235_1_362 P m i)

omit hf hc in
theorem ec85815_5235_1_370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) ec85815_5235_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_94 ec85815_5235_1_4) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_251 P m i ec85815_5235_1_4 ec85815_5235_1_65 ec85815_5235_1_44 (ec85815_5235_1_362 P m i)

omit hf hc in
theorem ec85815_5235_1_373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_5235_1_11) ec85815_5235_1_146 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_5235_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_5235_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_113 ec85815_5235_1_146) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_260 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_5235_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_5235_1_11) ec85815_5235_1_113 ec85815_5235_1_146 (ec85815_5235_1_365 P m i)

omit hf hc in
theorem ec85815_5235_1_380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (ec85815_5235_1_34 P) ec85815_5235_1_108 → @LE.le.{0} Real Real.instLE ec85815_5235_1_65 (ec85815_5235_1_34 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_103 ec85815_5235_1_108) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_260 P m i ec85815_5235_1_65 (ec85815_5235_1_34 P) ec85815_5235_1_103 ec85815_5235_1_108 (ec85815_5235_1_368 P m i)

omit hf hc in
theorem ec85815_5235_1_406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5235_1_29 ec85815_5235_1_15)) (Nat.add ec85815_5235_1_133 ec85815_5235_1_134) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_324 P m i (ec85815_5235_1_313 P m i)

omit hf hc in
theorem ec85815_5235_1_407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) ec85815_5235_1_17 ec85815_5235_1_123 → @Eq.{1} Real ec85815_5235_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5235_1_29 ec85815_5235_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_186 ec85815_5235_1_123) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_262 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5235_1_29 ec85815_5235_1_15) ec85815_5235_1_17 ec85815_5235_1_186 ec85815_5235_1_123 (ec85815_5235_1_406 P m i)

omit hf hc in
theorem ec85815_5235_1_408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_5235_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_5235_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_113 ec85815_5235_1_146) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_373 P m i (ec85815_5235_1_294 P m i)

omit hf hc in
theorem ec85815_5235_1_409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_113 ec85815_5235_1_146) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_408 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit hf hc in
theorem ec85815_5235_1_412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.mul (Nat.succ (nat_lit 289910291097599)) ec85815_5235_1_184) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_253 P m i ec85815_5235_1_184 Bool.false (nat_lit 289910291097599) (ec85815_5235_1_409 P m i)

omit hf hc in
theorem ec85815_5235_1_415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) ec85815_5235_1_166 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_185 ec85815_5235_1_166) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_257 P m i ec85815_5235_1_185 ec85815_5235_1_166 Bool.false Bool.false (ec85815_5235_1_412 P m i)

omit hf hc in
theorem ec85815_5235_1_418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real ec85815_5235_1_14 ec85815_5235_1_56 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_111 ec85815_5235_1_131) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_367 P m i (ec85815_5235_1_318 P m i)

omit hf hc in
theorem ec85815_5235_1_419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_111 ec85815_5235_1_131) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_418 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit hf hc in
theorem ec85815_5235_1_421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.mul (Nat.succ (nat_lit 74217034520985599)) ec85815_5235_1_176) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_253 P m i ec85815_5235_1_176 Bool.false (nat_lit 74217034520985599) (ec85815_5235_1_419 P m i)

omit hf hc in
theorem ec85815_5235_1_427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real ec85815_5235_1_65 ec85815_5235_1_17 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_122 ec85815_5235_1_105) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_336 P m i (ec85815_5235_1_370 P m i)

omit hf hc in
theorem ec85815_5235_1_428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_122 ec85815_5235_1_105) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_427 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec85815_5235_1_64 Bool.false (nat_lit 1000000) (nat_lit 1) ec85815_5235_1_62)

omit hf hc in
theorem ec85815_5235_1_430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.mul (Nat.succ (nat_lit 12369505753497599)) ec85815_5235_1_170) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_253 P m i ec85815_5235_1_170 Bool.false (nat_lit 12369505753497599) (ec85815_5235_1_428 P m i)

omit hf hc in
theorem ec85815_5235_1_431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) ec85815_5235_1_225 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_172 ec85815_5235_1_225) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_257 P m i ec85815_5235_1_172 ec85815_5235_1_225 Bool.false Bool.false (ec85815_5235_1_430 P m i)

omit hf hc in
theorem ec85815_5235_1_433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE ec85815_5235_1_65 (ec85815_5235_1_34 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_103 ec85815_5235_1_108) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_380 P m i (ec85815_5235_1_364 P m i)

omit hf hc in
theorem ec85815_5235_1_440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real ec85815_5235_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5235_1_29 ec85815_5235_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_186 ec85815_5235_1_123) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_407 P m i (ec85815_5235_1_331 P m i)

omit hf hc in
theorem ec85815_5235_1_441 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_186 ec85815_5235_1_123) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_440 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

omit hf hc in
theorem ec85815_5235_1_442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.mul (Nat.succ (nat_lit 12369505753497599)) ec85815_5235_1_211) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_253 P m i ec85815_5235_1_211 Bool.false (nat_lit 12369505753497599) (ec85815_5235_1_441 P m i)

omit hf hc in
theorem ec85815_5235_1_443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) ec85815_5235_1_177 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_212 ec85815_5235_1_177) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_257 P m i ec85815_5235_1_212 ec85815_5235_1_177 Bool.false Bool.false (ec85815_5235_1_442 P m i)

omit hf hc in
theorem ec85815_5235_1_457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_212 ec85815_5235_1_177) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_443 P m i (ec85815_5235_1_421 P m i)

omit hf hc in
theorem ec85815_5235_1_464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_172 ec85815_5235_1_225) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_431 P m i (ec85815_5235_1_457 P m i)

omit hf hc in
theorem ec85815_5235_1_465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) ec85815_5235_1_228 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_230 ec85815_5235_1_228) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_257 P m i ec85815_5235_1_230 ec85815_5235_1_228 Bool.false Bool.false (ec85815_5235_1_464 P m i)

omit hf hc in
theorem ec85815_5235_1_470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_257 P m i

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


