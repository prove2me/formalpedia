-- Prove2me | Definitions.hex_e8.hex_f2.Def_OAIQ844VE518
-- name    : OAIQ844VE518
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T04:39:21.104687+00:00
-- url     : https://prove2.me/theorems/e8f22bbb-5e8c-5678-b5dd-3ba5c7e44ca2
-- title:
--   Definitions bundle OAIQ844VE518 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 291 declarations of OpenAI's Lean: 223 definitions and 68 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1002`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1003`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1009`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1014`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1016`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1031`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1034`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1036`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1038`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1050`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1052`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1061`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1064`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1084`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1088`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1089`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1090`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1145`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1151`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1158`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1166`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1176`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1183`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1189`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1197`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1198`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1203`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1211`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1212` and 183 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE509`, `OAIQ844VE510`, `OAIQ844VE511` and `OAIQ844VE512` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE522` and `OAIQ844VE523`.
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
import Definitions.hex_00.hex_2d.Def_OAIQ844VE509
import Definitions.hex_2f.hex_4d.Def_OAIQ844VE510
import Definitions.hex_98.hex_9b.Def_OAIQ844VE511
import Definitions.hex_dd.hex_5a.Def_OAIQ844VE512

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec85815_5068_1_411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec85815_5068_1_13) (Nat.mul (nat_lit 1) ec85815_5068_1_219) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_368 P f ec85815_5068_1_13 ec85815_5068_1_219 (nat_lit 1) (ec85815_5068_1_405 P f)

omit hf hc in
theorem ec85815_5068_1_417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) ec85815_5068_1_17 ec85815_5068_1_223 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5068_1_30 ec85815_5068_1_17) (Nat.add ec85815_5068_1_224 ec85815_5068_1_223) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_373 P f ec85815_5068_1_30 ec85815_5068_1_17 ec85815_5068_1_224 ec85815_5068_1_223 (ec85815_5068_1_411 P f)

omit hf hc in
theorem ec85815_5068_1_419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec85815_5068_1_40 P)) (Nat.mul (nat_lit 3) ec85815_5068_1_215) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_368 P f (ec85815_5068_1_40 P) ec85815_5068_1_215 (nat_lit 3) (ec85815_5068_1_412 P f)

omit hf hc in
theorem ec85815_5068_1_424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (ec85815_5068_1_122 P) ec85815_5068_1_207 → @Eq.{1} Real (ec85815_5068_1_122 P) (ec85815_5068_1_105 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_214 ec85815_5068_1_207) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_372 P f (ec85815_5068_1_105 P) (ec85815_5068_1_122 P) ec85815_5068_1_214 ec85815_5068_1_207 (ec85815_5068_1_422 P f)

omit hf hc in
theorem ec85815_5068_1_461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5068_1_30 ec85815_5068_1_17) (Nat.add ec85815_5068_1_224 ec85815_5068_1_223) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_417 P f (ec85815_5068_1_399 P f)

omit hf hc in
theorem ec85815_5068_1_503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_5068_1_101 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec85815_5068_1_40 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_209 ec85815_5068_1_218) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_436 P f (ec85815_5068_1_419 P f)

omit hf hc in
theorem ec85815_5068_1_504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_209 ec85815_5068_1_218) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_503 P f (ec85815_5068_1_73 P).2.1

omit hf hc in
theorem ec85815_5068_1_513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_5068_1_285) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_377 P f ec85815_5068_1_285 Bool.false (nat_lit 12799) (ec85815_5068_1_504 P f)

omit hf hc in
theorem ec85815_5068_1_516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) ec85815_5068_1_13 ec85815_5068_1_219 → @Eq.{1} Real ec85815_5068_1_13 ec85815_5068_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_160 ec85815_5068_1_219) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_372 P f ec85815_5068_1_90 ec85815_5068_1_13 ec85815_5068_1_160 ec85815_5068_1_219 (ec85815_5068_1_505 P f)

omit hf hc in
theorem ec85815_5068_1_520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_5068_1_122 P) (ec85815_5068_1_105 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_214 ec85815_5068_1_207) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_424 P f (ec85815_5068_1_438 P f)

omit hf hc in
theorem ec85815_5068_1_524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_214 ec85815_5068_1_207) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_520 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec85815_5068_1_120 P) (ec85815_5068_1_100 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_5068_1_120 P) (ec85815_5068_1_100 P) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_5068_1_38 (ec85815_5068_1_100 P) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)))

omit hf hc in
theorem ec85815_5068_1_526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) ec85815_5068_1_313 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_288 ec85815_5068_1_313) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_370 P f ec85815_5068_1_288 ec85815_5068_1_313 Bool.false Bool.false (ec85815_5068_1_513 P f)

omit hf hc in
theorem ec85815_5068_1_530 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_5068_1_282) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_377 P f ec85815_5068_1_282 Bool.false (nat_lit 12799) (ec85815_5068_1_524 P f)

omit hf hc in
theorem ec85815_5068_1_537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real ec85815_5068_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5068_1_30 ec85815_5068_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_212 ec85815_5068_1_292) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_430 P f (ec85815_5068_1_461 P f)

omit hf hc in
theorem ec85815_5068_1_538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_212 ec85815_5068_1_292) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_537 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

omit hf hc in
theorem ec85815_5068_1_540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_5068_1_312) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_377 P f ec85815_5068_1_312 Bool.false (nat_lit 12799) (ec85815_5068_1_538 P f)

omit hf hc in
theorem ec85815_5068_1_548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real ec85815_5068_1_13 ec85815_5068_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_160 ec85815_5068_1_219) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_516 P f (ec85815_5068_1_405 P f)

omit hf hc in
theorem ec85815_5068_1_549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_160 ec85815_5068_1_219) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_548 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit hf hc in
theorem ec85815_5068_1_556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 1157627110399)) ec85815_5068_1_262) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_377 P f ec85815_5068_1_262 Bool.false (nat_lit 1157627110399) (ec85815_5068_1_549 P f)

omit hf hc in
theorem ec85815_5068_1_606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_290 ec85815_5068_1_268) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_480 P f (ec85815_5068_1_556 P f)

omit hf hc in
theorem ec85815_5068_1_609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_288 ec85815_5068_1_313) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_526 P f (ec85815_5068_1_540 P f)

omit hf hc in
theorem ec85815_5068_1_610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) ec85815_5068_1_319 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_329 ec85815_5068_1_319) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_370 P f ec85815_5068_1_329 ec85815_5068_1_319 Bool.false Bool.false (ec85815_5068_1_609 P f)

omit hf hc in
theorem ec85815_5068_1_611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_279 ec85815_5068_1_284) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_555 P f (ec85815_5068_1_530 P f)

omit hf hc in
theorem ec85815_5068_1_625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_256 ec85815_5068_1_318) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_593 P f (ec85815_5068_1_611 P f)

omit hf hc in
theorem ec85815_5068_1_626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) ec85815_5068_1_343 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_330 ec85815_5068_1_343) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_370 P f ec85815_5068_1_330 ec85815_5068_1_343 Bool.false Bool.false (ec85815_5068_1_625 P f)

omit hf hc in
theorem ec85815_5068_1_628 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_329 ec85815_5068_1_319) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_610 P f (ec85815_5068_1_606 P f)

omit hf hc in
theorem ec85815_5068_1_634 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_330 ec85815_5068_1_343) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_626 P f (ec85815_5068_1_628 P f)

omit hf hc in
theorem ec85815_5068_1_639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → Not (@LE.le.{0} Real Real.instLE (ec85815_5068_1_238 P f) (ec85815_5068_1_130 f)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (h : Not (@LE.le.{0} Real Real.instLE (ec85815_5068_1_238 P f) (ec85815_5068_1_130 f))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) (Nat.add ec85815_5068_1_380 ec85815_5068_1_381) (ec85815_5068_1_635 P f ec85815_5068_1_380 ec85815_5068_1_381 Bool.true Bool.true (ec85815_5068_1_635 P f ec85815_5068_1_348 ec85815_5068_1_357 Bool.true Bool.false (ec85815_5068_1_635 P f ec85815_5068_1_322 ec85815_5068_1_337 Bool.true Bool.false (ec85815_5068_1_635 P f ec85815_5068_1_281 ec85815_5068_1_287 Bool.true Bool.true (ec85815_5068_1_636 P f ec85815_5068_1_280 Bool.true (nat_lit 12799) (ec85815_5068_1_531 P f (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec85815_5068_1_132 f) (ec85815_5068_1_637 P f) (ec85815_5068_1_638 P f h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec85815_5068_1_22 (ec85815_5068_1_183 f) ec85815_5068_1_112 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5068_1_132 f) (nat_lit 0) ec85815_5068_1_56 (ec85815_5068_1_200 f) (ec85815_5068_1_303 f) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (ec85815_5068_1_237 f Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_5068_1_195 f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5068_1_75 f) (nat_lit 0) ec85815_5068_1_45 (ec85815_5068_1_203 f) (ec85815_5068_1_317 f) (ec85815_5068_1_261 P f hf)) (ec85815_5068_1_350 f)))))) (ec85815_5068_1_620 P f)) (ec85815_5068_1_631 P f)) (ec85815_5068_1_634 P f)) (ec85815_5068_1_633 P f (ec85815_5068_1_630 P f hf (ec85815_5068_1_635 P f ec85815_5068_1_323 ec85815_5068_1_332 Bool.false Bool.false (ec85815_5068_1_571 P f (ec85815_5068_1_636 P f ec85815_5068_1_298 Bool.false (nat_lit 12799) (ec85815_5068_1_612 P f ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_5068_1_181 P f) (ec85815_5068_1_123 P)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5068_1_132 f) (ec85815_5068_1_637 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec85815_5068_1_22 (ec85815_5068_1_183 f) ec85815_5068_1_112 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5068_1_132 f) (nat_lit 0) ec85815_5068_1_56 (ec85815_5068_1_200 f) (ec85815_5068_1_303 f) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec85815_5068_1_237 f Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_5068_1_195 f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5068_1_75 f) (nat_lit 0) ec85815_5068_1_45 (ec85815_5068_1_203 f) (ec85815_5068_1_317 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules f ec85815_5068_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1) (ec85815_5068_1_350 f))) (ec85815_5068_1_638 P f h)))))) (ec85815_5068_1_624 P f hf))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
omit hc in
lemma leak_le : leak P f ≤ f ^ 4 / 2 := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec85815_5068_1_238 P f) (ec85815_5068_1_130 f)) (ec85815_5068_1_639 P f hf))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_170 :
    Nat :=
  ec85815_5526_1_130 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_228 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_5526_1_170

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_302 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec85815_5526_1_272

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_312 :
    Nat :=
  Nat.mul (nat_lit 2110567) ec85815_5526_1_267

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_327 :
    Nat :=
  ec85815_5526_1_226 ec85815_5526_1_0

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_332 :
    Nat :=
  ec85815_5526_1_213 ec85815_5526_1_0

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_345 :
    Nat :=
  ec85815_5526_1_293 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_398 :
    Nat :=
  ec85815_5526_1_213 ec85815_5526_1_120

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_407 :
    Nat :=
  Nat.mul (nat_lit 512) ec85815_5526_1_327

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_413 :
    Nat :=
  Nat.mul (nat_lit 263925) ec85815_5526_1_345

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_426 :
    Nat :=
  ec85815_5526_1_293 ec85815_5526_1_16

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_427 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_5526_1_332

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_478 :
    Nat :=
  ec85815_5526_1_299 ec85815_5526_1_163

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_490 :
    Nat :=
  Nat.mul (nat_lit 64) ec85815_5526_1_478

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_585 :
    Nat :=
  Nat.add ec85815_5526_1_312 ec85815_5526_1_407

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_586 :
    Nat :=
  Nat.add ec85815_5526_1_398 ec85815_5526_1_302

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_608 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_585

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_679 :
    Nat :=
  Nat.add ec85815_5526_1_413 ec85815_5526_1_490

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_709 :
    Nat :=
  ec85815_5526_1_43 ec85815_5526_1_679

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_711 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_704

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_713 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_704

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_720 :
    Nat :=
  ec85815_5526_1_713 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_721 :
    Nat :=
  ec85815_5526_1_711 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_736 :
    Nat :=
  ec85815_5526_1_713 ec85815_5526_1_42

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_737 :
    Nat :=
  ec85815_5526_1_711 ec85815_5526_1_42

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_739 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec85815_5526_1_720

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_741 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_5526_1_720

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_742 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec85815_5526_1_721

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_743 :
    Nat :=
  Nat.add ec85815_5526_1_427 ec85815_5526_1_586

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_759 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_5526_1_736

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_761 :
    Nat :=
  ec85815_5526_1_711 ec85815_5526_1_100

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_769 :
    Nat :=
  ec85815_5526_1_713 ec85815_5526_1_100

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_775 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_772

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_776 :
    Nat :=
  ec85815_5526_1_43 ec85815_5526_1_743

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_777 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_772

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_778 :
    Nat → Nat :=
  Nat.add ec85815_5526_1_769

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_780 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 58330670796405857679571943423)) ec85815_5526_1_741

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_784 :
    Nat :=
  ec85815_5526_1_777 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_795 :
    Nat :=
  ec85815_5526_1_711 ec85815_5526_1_161

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_796 :
    Nat :=
  ec85815_5526_1_713 ec85815_5526_1_161

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_799 :
    Nat :=
  ec85815_5526_1_775 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_808 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_759

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_814 :
    Nat :=
  ec85815_5526_1_775 ec85815_5526_1_13

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_816 :
    Nat :=
  ec85815_5526_1_713 ec85815_5526_1_238

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_818 :
    Nat :=
  ec85815_5526_1_711 ec85815_5526_1_238

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_828 :
    Nat :=
  ec85815_5526_1_777 ec85815_5526_1_13

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_832 :
    Nat :=
  ec85815_5526_1_775 ec85815_5526_1_98

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_833 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec85815_5526_1_814

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_835 :
    Nat :=
  ec85815_5526_1_711 ec85815_5526_1_329

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_841 :
    Nat :=
  ec85815_5526_1_777 ec85815_5526_1_98

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_843 :
    Nat :=
  ec85815_5526_1_713 ec85815_5526_1_329

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_844 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_5526_1_828

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_848 :
    Nat :=
  Nat.mul (nat_lit 70) ec85815_5526_1_828

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_858 :
    Nat :=
  ec85815_5526_1_775 ec85815_5526_1_162

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_859 :
    Nat :=
  ec85815_5526_1_711 ec85815_5526_1_386

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_866 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_5526_1_832

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_868 :
    Nat :=
  ec85815_5526_1_777 ec85815_5526_1_162

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_871 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_5526_1_841

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_873 :
    Nat :=
  ec85815_5526_1_713 ec85815_5526_1_386

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_877 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 595829833580818517196729)) ec85815_5526_1_844

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_881 :
    Nat :=
  Nat.mul (nat_lit 10000) ec85815_5526_1_859

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_882 :
    Nat :=
  ec85815_5526_1_711 ec85815_5526_1_458

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_885 :
    Nat :=
  ec85815_5526_1_713 ec85815_5526_1_458

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_888 :
    Nat :=
  ec85815_5526_1_775 ec85815_5526_1_274

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_889 :
    Nat :=
  Nat.mul (nat_lit 350) ec85815_5526_1_873

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_892 :
    Nat :=
  ec85815_5526_1_777 ec85815_5526_1_274

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_898 :
    Nat :=
  ec85815_5526_1_777 ec85815_5526_1_318

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_904 :
    Nat :=
  ec85815_5526_1_713 ec85815_5526_1_469

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_906 :
    Nat :=
  ec85815_5526_1_775 ec85815_5526_1_318

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_907 :
    Nat :=
  ec85815_5526_1_711 ec85815_5526_1_469

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_910 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_5526_1_882

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_918 :
    Nat :=
  ec85815_5526_1_711 ec85815_5526_1_503

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_928 :
    Nat :=
  ec85815_5526_1_777 ec85815_5526_1_416

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_929 :
    Nat :=
  ec85815_5526_1_713 ec85815_5526_1_503

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_930 :
    Nat :=
  ec85815_5526_1_775 ec85815_5526_1_416

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_952 :
    Nat :=
  ec85815_5526_1_775 ec85815_5526_1_459

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_955 :
    Nat :=
  ec85815_5526_1_711 ec85815_5526_1_523

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_963 :
    Nat :=
  Nat.mul (nat_lit 4) ec85815_5526_1_930

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_970 :
    Nat :=
  ec85815_5526_1_777 ec85815_5526_1_459

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_976 :
    Nat :=
  ec85815_5526_1_713 ec85815_5526_1_523

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1002 :
    Nat :=
  Nat.mul (nat_lit 220) ec85815_5526_1_970

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1003 :
    Nat :=
  Nat.mul (nat_lit 350) ec85815_5526_1_952

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1009 :
    Nat :=
  ec85815_5526_1_777 ec85815_5526_1_466

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1014 :
    Nat :=
  ec85815_5526_1_775 ec85815_5526_1_466

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1016 :
    Nat :=
  ec85815_5526_1_711 ec85815_5526_1_547

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1031 :
    Nat :=
  ec85815_5526_1_713 ec85815_5526_1_575

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1034 :
    Nat :=
  ec85815_5526_1_711 ec85815_5526_1_575

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1036 :
    Nat :=
  ec85815_5526_1_777 ec85815_5526_1_497

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1038 :
    Nat :=
  ec85815_5526_1_775 ec85815_5526_1_497

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1050 :
    Nat :=
  ec85815_5526_1_775 ec85815_5526_1_520

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1052 :
    Nat :=
  ec85815_5526_1_777 ec85815_5526_1_520

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1061 :
    Nat :=
  ec85815_5526_1_713 ec85815_5526_1_596

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1064 :
    Nat :=
  ec85815_5526_1_711 ec85815_5526_1_596

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1084 :
    Nat :=
  ec85815_5526_1_775 ec85815_5526_1_548

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1088 :
    Nat :=
  ec85815_5526_1_711 ec85815_5526_1_614

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1089 :
    Nat :=
  ec85815_5526_1_777 ec85815_5526_1_548

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1090 :
    Nat :=
  ec85815_5526_1_713 ec85815_5526_1_614

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1101 :
    Nat :=
  ec85815_5526_1_713 ec85815_5526_1_643

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1108 :
    Nat :=
  ec85815_5526_1_775 ec85815_5526_1_571

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1112 :
    Nat :=
  ec85815_5526_1_711 ec85815_5526_1_643

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1115 :
    Nat :=
  ec85815_5526_1_777 ec85815_5526_1_571

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1120 :
    Nat :=
  ec85815_5526_1_775 ec85815_5526_1_597

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1124 :
    Nat :=
  ec85815_5526_1_711 ec85815_5526_1_680

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1127 :
    Nat :=
  ec85815_5526_1_713 ec85815_5526_1_680

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1130 :
    Nat :=
  ec85815_5526_1_777 ec85815_5526_1_597

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1133 :
    Nat :=
  ec85815_5526_1_777 ec85815_5526_1_613

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1134 :
    Nat :=
  ec85815_5526_1_775 ec85815_5526_1_613

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1135 :
    Nat :=
  Nat.mul (nat_lit 5) ec85815_5526_1_1127

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1145 :
    Nat :=
  ec85815_5526_1_775 ec85815_5526_1_649

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1151 :
    Nat :=
  ec85815_5526_1_777 ec85815_5526_1_649

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1158 :
    Nat :=
  ec85815_5526_1_777 ec85815_5526_1_672

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1166 :
    Nat :=
  ec85815_5526_1_775 ec85815_5526_1_672

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1176 :
    Nat :=
  ec85815_5526_1_777 ec85815_5526_1_696

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1183 :
    Nat :=
  ec85815_5526_1_775 ec85815_5526_1_696

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1189 :
    Nat :=
  ec85815_5526_1_775 ec85815_5526_1_718

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1197 :
    Nat :=
  Nat.mul (nat_lit 5) ec85815_5526_1_1176

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1198 :
    Nat :=
  ec85815_5526_1_777 ec85815_5526_1_718

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1203 :
    Nat :=
  ec85815_5526_1_775 ec85815_5526_1_740

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1211 :
    Nat :=
  ec85815_5526_1_778 ec85815_5526_1_739

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1212 :
    Nat :=
  ec85815_5526_1_777 ec85815_5526_1_740

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1213 :
    Nat :=
  ec85815_5526_1_778 ec85815_5526_1_769

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1224 :
    Nat :=
  ec85815_5526_1_778 ec85815_5526_1_796

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1233 :
    Nat :=
  Nat.add ec85815_5526_1_780 ec85815_5526_1_808

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1287 :
    Nat :=
  Nat.add ec85815_5526_1_866 ec85815_5526_1_848

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1290 :
    Nat :=
  Nat.add ec85815_5526_1_873 ec85815_5526_1_843

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1303 :
    Nat :=
  ec85815_5526_1_31 ec85815_5526_1_1290

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1304 :
    Nat :=
  Nat.add ec85815_5526_1_918 ec85815_5526_1_818

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1305 :
    Nat :=
  Nat.add ec85815_5526_1_858 ec85815_5526_1_888

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1340 :
    Nat :=
  Nat.add ec85815_5526_1_737 ec85815_5526_1_1101

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1360 :
    Nat :=
  Nat.add ec85815_5526_1_889 ec85815_5526_1_976

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1361 :
    Nat :=
  Nat.add ec85815_5526_1_742 ec85815_5526_1_1124

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1366 :
    Nat :=
  Nat.add ec85815_5526_1_1064 ec85815_5526_1_816

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1374 :
    Nat :=
  Nat.add ec85815_5526_1_1009 ec85815_5526_1_871

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1378 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_1340

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1383 :
    Nat :=
  Nat.add ec85815_5526_1_970 ec85815_5526_1_898

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1387 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_1366

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1389 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_1360

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1390 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3162111999)) ec85815_5526_1_1361

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1392 :
    Nat :=
  Nat.add ec85815_5526_1_955 ec85815_5526_1_929

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1394 :
    Nat :=
  Nat.add ec85815_5526_1_1120 ec85815_5526_1_784

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1397 :
    Nat :=
  Nat.add ec85815_5526_1_1050 ec85815_5526_1_868

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1398 :
    Nat :=
  ec85815_5526_1_47 ec85815_5526_1_1383

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1404 :
    Nat :=
  ec85815_5526_1_49 ec85815_5526_1_1394

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1405 :
    Nat :=
  ec85815_5526_1_49 ec85815_5526_1_1397

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1406 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_1392

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1411 :
    Nat :=
  Nat.add ec85815_5526_1_881 ec85815_5526_1_1090

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1412 :
    Nat :=
  Nat.add ec85815_5526_1_1089 ec85815_5526_1_892

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1416 :
    Nat :=
  Nat.add ec85815_5526_1_835 ec85815_5526_1_1135

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1418 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_1411

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1419 :
    Nat :=
  Nat.add ec85815_5526_1_907 ec85815_5526_1_1112

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1423 :
    Nat :=
  Nat.add ec85815_5526_1_1016 ec85815_5526_1_1031

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1426 :
    Nat :=
  ec85815_5526_1_31 ec85815_5526_1_1416

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1430 :
    Nat :=
  Nat.add ec85815_5526_1_1002 ec85815_5526_1_1052

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1433 :
    Nat :=
  Nat.add ec85815_5526_1_1203 ec85815_5526_1_799

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1437 :
    Nat :=
  Nat.add ec85815_5526_1_833 ec85815_5526_1_1183

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1440 :
    Nat :=
  ec85815_5526_1_49 ec85815_5526_1_1430

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1445 :
    Nat :=
  Nat.add ec85815_5526_1_795 ec85815_5526_1_1213

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1447 :
    Nat :=
  Nat.add ec85815_5526_1_1108 ec85815_5526_1_1003

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1450 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 32299)) ec85815_5526_1_1437

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1458 :
    Nat :=
  Nat.add ec85815_5526_1_1088 ec85815_5526_1_1061

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1460 :
    Nat :=
  ec85815_5526_1_49 ec85815_5526_1_1447

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1465 :
    Nat :=
  Nat.add ec85815_5526_1_1166 ec85815_5526_1_928

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1467 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_1458

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1468 :
    Nat :=
  Nat.add ec85815_5526_1_906 ec85815_5526_1_1197

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1469 :
    Nat :=
  Nat.add ec85815_5526_1_1084 ec85815_5526_1_1115

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1474 :
    Nat :=
  ec85815_5526_1_58 ec85815_5526_1_1465

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1475 :
    Nat :=
  Nat.add ec85815_5526_1_910 ec85815_5526_1_1211

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1482 :
    Nat :=
  Nat.add ec85815_5526_1_1036 ec85815_5526_1_1151

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1487 :
    Nat :=
  ec85815_5526_1_47 ec85815_5526_1_1468

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1488 :
    Nat :=
  ec85815_5526_1_49 ec85815_5526_1_1469

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1500 :
    Nat :=
  Nat.add ec85815_5526_1_963 ec85815_5526_1_1212

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1507 :
    Nat :=
  ec85815_5526_1_49 ec85815_5526_1_1500

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1514 :
    Nat :=
  Nat.add ec85815_5526_1_1134 ec85815_5526_1_1145

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1518 :
    Nat :=
  Nat.add ec85815_5526_1_1034 ec85815_5526_1_1224

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1521 :
    Nat :=
  Nat.add ec85815_5526_1_1287 ec85815_5526_1_877

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1526 :
    Nat :=
  Nat.add ec85815_5526_1_1183 ec85815_5526_1_1158

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1529 :
    Nat :=
  Nat.add ec85815_5526_1_1304 ec85815_5526_1_904

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1530 :
    Nat :=
  ec85815_5526_1_58 ec85815_5526_1_1526

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1538 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_1529

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1571 :
    Nat :=
  Nat.add ec85815_5526_1_1305 ec85815_5526_1_1133

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1575 :
    Nat :=
  Nat.add ec85815_5526_1_1419 ec85815_5526_1_885

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1582 :
    Nat :=
  ec85815_5526_1_49 ec85815_5526_1_1571

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1584 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_1575

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1597 :
    Nat :=
  Nat.add ec85815_5526_1_1038 ec85815_5526_1_1412

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1602 :
    Nat :=
  ec85815_5526_1_49 ec85815_5526_1_1597

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1612 :
    Nat :=
  Nat.add ec85815_5526_1_1189 ec85815_5526_1_1374

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1614 :
    Nat :=
  ec85815_5526_1_49 ec85815_5526_1_1612

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1623 :
    Nat :=
  Nat.add ec85815_5526_1_1014 ec85815_5526_1_1482

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1628 :
    Nat :=
  ec85815_5526_1_49 ec85815_5526_1_1623

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1642 :
    Nat :=
  Nat.add ec85815_5526_1_1433 ec85815_5526_1_1198

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1650 :
    Nat :=
  ec85815_5526_1_49 ec85815_5526_1_1642

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1667 :
    Nat :=
  Nat.add ec85815_5526_1_1514 ec85815_5526_1_1130

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1671 :
    Nat :=
  Nat.add ec85815_5526_1_1303 ec85815_5526_1_1406

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1673 :
    Nat :=
  ec85815_5526_1_49 ec85815_5526_1_1667

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1685 :
    Nat :=
  Nat.add ec85815_5526_1_1389 ec85815_5526_1_1387

omit hf hc in
theorem ec85815_5526_1_1712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_773 P) (ec85815_5526_1_145 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ (ec85815_5526_1_872 P C).1 (ec85815_5526_1_1484 P) (ec85815_5526_1_1048 P C)

omit hf hc in
theorem ec85815_5526_1_1713 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_756 P) (ec85815_5526_1_145 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ (ec85815_5526_1_870 P C).1 (ec85815_5526_1_1476 P) (ec85815_5526_1_1048 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1715 :
    Nat :=
  Nat.add ec85815_5526_1_1475 ec85815_5526_1_1390

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1718 :
    Nat :=
  Nat.add ec85815_5526_1_1426 ec85815_5526_1_1445

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1722 :
    Nat :=
  Nat.add ec85815_5526_1_1423 ec85815_5526_1_1467

omit hf hc in
theorem ec85815_5526_1_1723 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec85815_5526_1_283 (ec85815_5526_1_1196 P) ec85815_5526_1_163 (ec85815_5526_1_1060 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1249 P ec85815_5526_1_163 (ec85815_5526_1_167 P) (ec85815_5526_1_1060 P) (ec85815_5526_1_1251 P)

omit hf hc in
theorem ec85815_5526_1_1724 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec85815_5526_1_154 (ec85815_5526_1_865 P) ec85815_5526_1_45 ec85815_5526_1_340 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_997 P ec85815_5526_1_45 (ec85815_5526_1_529 P) ec85815_5526_1_340 (ec85815_5526_1_1548 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1726 :
    Nat :=
  Nat.add ec85815_5526_1_1507 ec85815_5526_1_1405

omit hf hc in
theorem ec85815_5526_1_1729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec85815_5526_1_168 (ec85815_5526_1_876 P) ec85815_5526_1_56 ec85815_5526_1_348 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1023 P ec85815_5526_1_56 (ec85815_5526_1_529 P) ec85815_5526_1_348 (ec85815_5526_1_1557 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1734 :
    Nat :=
  Nat.add ec85815_5526_1_1440 ec85815_5526_1_1488

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1735 :
    Nat :=
  Nat.add ec85815_5526_1_1460 ec85815_5526_1_1474

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1740 :
    Nat :=
  Nat.add ec85815_5526_1_1518 ec85815_5526_1_1418

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1742 :
    Nat :=
  Nat.add ec85815_5526_1_1538 ec85815_5526_1_1378

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1757 :
    Nat :=
  Nat.add ec85815_5526_1_1530 ec85815_5526_1_1487

omit hf hc in
theorem ec85815_5526_1_1758 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 (ec85815_5526_1_961 P) ec85815_5526_1_48 ec85815_5526_1_357 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1100 P ec85815_5526_1_48 ec85815_5526_1_594 ec85815_5526_1_357 (ec85815_5526_1_1606 P)

omit hf hc in
theorem ec85815_5526_1_1759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 553406695424) ec85815_5526_1_177 (ec85815_5526_1_1268 P) ec85815_5526_1_120 (ec85815_5526_1_897 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1315 P ec85815_5526_1_120 (ec85815_5526_1_684 P) (ec85815_5526_1_897 P) (ec85815_5526_1_1318 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1761 :
    Nat :=
  Nat.add ec85815_5526_1_1602 ec85815_5526_1_1404

omit hf hc in
theorem ec85815_5526_1_1762 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_773 P) (ec85815_5526_1_145 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_773 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_145 P C))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ (ec85815_5526_1_872 P C).2.2.2.2.2.2.2.2.2.2.1 (ec85815_5526_1_1712 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1783 :
    Nat :=
  Nat.add ec85815_5526_1_1450 ec85815_5526_1_1614

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1798 :
    Nat :=
  Nat.add ec85815_5526_1_1233 ec85815_5526_1_1722

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1809 :
    Nat :=
  Nat.add ec85815_5526_1_1398 ec85815_5526_1_1734

omit hf hc in
theorem ec85815_5526_1_1823 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec85815_5526_1_283 (ec85815_5526_1_1196 P) ec85815_5526_1_85 (ec85815_5526_1_894 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1249 P ec85815_5526_1_85 ec85815_5526_1_79 (ec85815_5526_1_894 P) (ec85815_5526_1_1723 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1829 :
    Nat :=
  Nat.add ec85815_5526_1_1673 ec85815_5526_1_1628

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1831 :
    Nat :=
  Nat.add ec85815_5526_1_1584 ec85815_5526_1_1715

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1837 :
    Nat :=
  Nat.add ec85815_5526_1_1521 ec85815_5526_1_1757

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1838 :
    Nat :=
  Nat.add ec85815_5526_1_1671 ec85815_5526_1_1685

omit hf hc in
theorem ec85815_5526_1_1839 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 553406695424) ec85815_5526_1_177 (ec85815_5526_1_1268 P) ec85815_5526_1_0 ec85815_5526_1_334 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1315 P ec85815_5526_1_0 (ec85815_5526_1_708 P) ec85815_5526_1_334 (ec85815_5526_1_1759 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1849 :
    Nat :=
  Nat.add ec85815_5526_1_1582 ec85815_5526_1_1761

omit hf hc in
theorem ec85815_5526_1_1852 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_481 f) (ec85815_5526_1_75 P C i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ (ec85815_5526_1_563 P C f i).1 ((ec85815_5526_1_367 f).1 (ec85815_5526_1_1502 P f hf)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5526_1_917 P C) (ec85815_5526_1_75 P C i) (ec85815_5526_1_1713 P C) (ec85815_5526_1_62 P C i))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1862 :
    Nat :=
  Nat.add ec85815_5526_1_1740 ec85815_5526_1_1718

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1864 :
    Nat :=
  Nat.add ec85815_5526_1_1650 ec85815_5526_1_1783

omit hf hc in
theorem ec85815_5526_1_1868 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec85815_5526_1_283 (ec85815_5526_1_1196 P) ec85815_5526_1_16 ec85815_5526_1_313 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1249 P ec85815_5526_1_16 (ec85815_5526_1_708 P) ec85815_5526_1_313 (ec85815_5526_1_1823 P)

omit hf hc in
theorem ec85815_5526_1_1872 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 553406695424) ec85815_5526_1_177 (ec85815_5526_1_1268 P)) ec85815_5526_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_177 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1316 P (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 553406695424)) (ec85815_5526_1_1839 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1887 :
    Nat :=
  Nat.add ec85815_5526_1_1726 ec85815_5526_1_1809

omit hf hc in
theorem ec85815_5526_1_1890 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 540911616) ec85815_5526_1_283 (ec85815_5526_1_1196 P)) ec85815_5526_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_283 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1248 P (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 540911616)) (ec85815_5526_1_1868 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1900 :
    Nat :=
  Nat.add ec85815_5526_1_1742 ec85815_5526_1_1831

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1907 :
    Nat :=
  Nat.add ec85815_5526_1_1735 ec85815_5526_1_1849

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1940 :
    Nat :=
  Nat.add ec85815_5526_1_1798 ec85815_5526_1_1862

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1955 :
    Nat :=
  Nat.add ec85815_5526_1_1829 ec85815_5526_1_1864

omit hf hc in
theorem ec85815_5526_1_1960 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_772 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i)

omit hf hc in
theorem ec85815_5526_1_1961 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_772 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i)

omit hf hc in
theorem ec85815_5526_1_1962 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i)

omit hf hc in
theorem ec85815_5526_1_1963 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i)

omit hf hc in
theorem ec85815_5526_1_1964 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_5526_1_1958 P C f i)

omit hf hc in
theorem ec85815_5526_1_1965 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_5526_1_1958 P C f i)

omit hf hc in
theorem ec85815_5526_1_1966 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_5526_1_1958 P C f i)

omit hf hc in
theorem ec85815_5526_1_1967 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_5526_1_1958 P C f i)

omit hf hc in
theorem ec85815_5526_1_1968 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_5526_1_1958 P C f i)

omit hf hc in
theorem ec85815_5526_1_1969 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_5526_1_1958 P C f i)

omit hf hc in
theorem ec85815_5526_1_1970 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_5526_1_1958 P C f i)

omit hf hc in
theorem ec85815_5526_1_1971 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_5526_1_1958 P C f i)

omit hf hc in
theorem ec85815_5526_1_1972 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_5526_1_1958 P C f i)

omit hf hc in
theorem ec85815_5526_1_1974 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec85815_5526_1_1958 P C f i)

omit hf hc in
theorem ec85815_5526_1_1979 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233322683185623430736093904924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233322683185623430736093904924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_704 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)

omit hf hc in
theorem ec85815_5526_1_1981 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)

omit hf hc in
theorem ec85815_5526_1_1982 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233322683185623430736093904924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233322683185623430736093904924) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)

omit hf hc in
theorem ec85815_5526_1_1983 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233322683185623430736093904924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233322683185623430736093904924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_704 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)

omit hf hc in
theorem ec85815_5526_1_1984 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_5526_1_1980 P C f i)

omit hf hc in
theorem ec85815_5526_1_1985 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_5526_1_1980 P C f i)

omit hf hc in
theorem ec85815_5526_1_1986 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_5526_1_1980 P C f i)

omit hf hc in
theorem ec85815_5526_1_1987 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_5526_1_1980 P C f i)

omit hf hc in
theorem ec85815_5526_1_1988 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_5526_1_1980 P C f i)

omit hf hc in
theorem ec85815_5526_1_1991 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_5526_1_1980 P C f i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1998 :
    Nat :=
  Nat.add ec85815_5526_1_1837 ec85815_5526_1_1887

omit hf hc in
theorem ec85815_5526_1_2000 :
    @LT.lt.{0} Real Real.instLT ec85815_5526_1_542 ec85815_5526_1_195 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec85815_5526_1_117 ec85815_5526_1_716 (Nat.add ec85815_5526_1_321 ec85815_5526_1_246) ec85815_5526_1_542 ec85815_5526_1_195 (Nat.mul (nat_lit 10) ec85815_5526_1_252) (Nat.mul (nat_lit 7) ec85815_5526_1_171) (ec85815_5526_1_825 ec85815_5526_1_519 ec85815_5526_1_252 (nat_lit 10) (ec85815_5526_1_809 ec85815_5526_1_55 ec85815_5526_1_519 ec85815_5526_1_328 ec85815_5526_1_804)) (ec85815_5526_1_815 ec85815_5526_1_134 ec85815_5526_1_171 (nat_lit 7) (ec85815_5526_1_806 (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec85815_5526_1_1429)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_5526_1_800 ec85815_5526_1_544 ec85815_5526_1_196 ec85815_5526_1_321 ec85815_5526_1_246 (ec85815_5526_1_815 ec85815_5526_1_519 ec85815_5526_1_230 (nat_lit 100) (ec85815_5526_1_806 ec85815_5526_1_55 ec85815_5526_1_519 ec85815_5526_1_328 ec85815_5526_1_804)) (ec85815_5526_1_825 ec85815_5526_1_134 ec85815_5526_1_180 (nat_lit 70) (ec85815_5526_1_809 (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec85815_5526_1_1429)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2005 :
    Nat :=
  Nat.add ec85815_5526_1_1838 ec85815_5526_1_1900

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2072 :
    Nat :=
  Nat.add ec85815_5526_1_1907 ec85815_5526_1_1955

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


