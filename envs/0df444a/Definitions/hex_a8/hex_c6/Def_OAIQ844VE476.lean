-- Prove2me | Definitions.hex_a8.hex_c6.Def_OAIQ844VE476
-- name    : OAIQ844VE476
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T01:25:53.143478+00:00
-- url     : https://prove2.me/theorems/a8c6efd0-38f1-5f6d-82b7-609a13ce51de
-- title:
--   Definitions bundle OAIQ844VE476 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 120 declarations of OpenAI's Lean: 24 definitions and 96 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_1021`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_364`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_592`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_597`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_682`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_686`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_692`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_706`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_720`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_840`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_844`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_847`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_852`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_880`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_905`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_907`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_972`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_980`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_995`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_219`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_249`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_304`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE463`, `OAIQ844VE464`, `OAIQ844VE466`, `OAIQ844VE467` and `OAIQ844VE468` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE481` and `OAIQ844VE482`.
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
import Definitions.hex_8d.hex_ef.Def_OAIQ844VE463
import Definitions.hex_22.hex_c9.Def_OAIQ844VE464
import Definitions.hex_db.hex_24.Def_OAIQ844VE466
import Definitions.hex_72.hex_2b.Def_OAIQ844VE467
import Definitions.hex_12.hex_4b.Def_OAIQ844VE468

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
@[reducible] noncomputable def ec85815_3236_1_364 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_3236_1_358

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_592 :
    Nat :=
  Nat.add ec85815_3236_1_364 ec85815_3236_1_369

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_597 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1314259991573299046)) ec85815_3236_1_592

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_682 :
    Nat :=
  ec85815_3236_1_25 ec85815_3236_1_677

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_686 :
    Nat :=
  Nat.add ec85815_3236_1_366 ec85815_3236_1_547

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_692 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 39582418569737006591)) ec85815_3236_1_686

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_706 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 154618822538035181)) ec85815_3236_1_701

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_720 :
    Nat :=
  Nat.add ec85815_3236_1_376 ec85815_3236_1_597

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_840 :
    Nat :=
  Nat.add ec85815_3236_1_682 ec85815_3236_1_726

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_844 :
    Nat :=
  Nat.add ec85815_3236_1_713 ec85815_3236_1_720

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_847 :
    Nat :=
  Nat.add ec85815_3236_1_706 ec85815_3236_1_729

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_852 :
    Nat :=
  Nat.add ec85815_3236_1_692 ec85815_3236_1_754

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_880 :
    Nat :=
  Nat.add ec85815_3236_1_691 ec85815_3236_1_840

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_905 :
    Nat :=
  Nat.add ec85815_3236_1_852 ec85815_3236_1_847

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_907 :
    Nat :=
  Nat.add ec85815_3236_1_844 ec85815_3236_1_859

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_972 :
    Nat :=
  Nat.add ec85815_3236_1_880 ec85815_3236_1_910

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_980 :
    Nat :=
  Nat.add ec85815_3236_1_900 ec85815_3236_1_905

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_995 :
    Nat :=
  Nat.add ec85815_3236_1_907 ec85815_3236_1_953

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_1021 :
    Nat :=
  Nat.add ec85815_3236_1_980 ec85815_3236_1_972

omit hf hc in
theorem ec85815_3236_1_1036 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_432 P f) (ec85815_3236_1_283 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ (ec85815_3236_1_579 P f).1 (ec85815_3236_1_1032 P f hf) ((ec85815_3236_1_278 P).2.1 (ec85815_3236_1_989 P))

omit hf hc in
theorem ec85815_3236_1_1041 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_3236_1_35) ec85815_3236_1_549 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_3236_1_68 ec85815_3236_1_35)) (Nat.add ec85815_3236_1_552 ec85815_3236_1_549) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_966 P C f ec85815_3236_1_68 ec85815_3236_1_35 ec85815_3236_1_552 ec85815_3236_1_549 (ec85815_3236_1_967 P C f ec85815_3236_1_36 ec85815_3236_1_546 (nat_lit 6) (ec85815_3236_1_956 P C f ec85815_3236_1_304 ec85815_3236_1_36 (ec85815_3236_1_926 P C f) (ec85815_3236_1_1031 P C f)))

omit hf hc in
theorem ec85815_3236_1_1050 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) ec85815_3236_1_240 ec85815_3236_1_534 → @Eq.{1} Real ec85815_3236_1_240 ec85815_3236_1_33 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_539 ec85815_3236_1_534) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_964 P C f ec85815_3236_1_33 ec85815_3236_1_240 ec85815_3236_1_539 ec85815_3236_1_534 (ec85815_3236_1_1038 P C f)

omit hf hc in
theorem ec85815_3236_1_1069 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_587 P f) (ec85815_3236_1_155 m ν)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ (ec85815_3236_1_637 P f m ν).1 (ec85815_3236_1_1036 P f hf) (ec85815_3236_1_1030 P C f m ν hf hc)

omit hf hc in
theorem ec85815_3236_1_1070 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_587 P f) (ec85815_3236_1_155 m ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_587 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_155 m ν))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ (ec85815_3236_1_637 P f m ν).2.2.2.2.2.2.2.2.2.2.1 (ec85815_3236_1_1069 P C f m ν hf hc)

omit hf hc in
theorem ec85815_3236_1_1083 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_3236_1_68 ec85815_3236_1_35)) (Nat.add ec85815_3236_1_552 ec85815_3236_1_549) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1041 P C f (ec85815_3236_1_956 P C f ec85815_3236_1_318 ec85815_3236_1_35 (ec85815_3236_1_928 P C f) (ec85815_3236_1_1025 P C f))

omit hf hc in
theorem ec85815_3236_1_1091 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) ec85815_3236_1_33 ec85815_3236_1_540 → @Eq.{1} Real ec85815_3236_1_33 ec85815_3236_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_744 ec85815_3236_1_540) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_964 P C f ec85815_3236_1_125 ec85815_3236_1_33 ec85815_3236_1_744 ec85815_3236_1_540 (ec85815_3236_1_1083 P C f)

omit hf hc in
theorem ec85815_3236_1_1117 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_3236_1_202 P))) (Nat.mul (nat_lit 65536) ec85815_3236_1_510) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_967 P C f (ec85815_3236_1_202 P) ec85815_3236_1_510 (nat_lit 65536) (ec85815_3236_1_1108 P C f)

omit hf hc in
theorem ec85815_3236_1_1128 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_173 P) ec85815_3236_1_103) ec85815_3236_1_622 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_3236_1_202 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_173 P) ec85815_3236_1_103) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_517 ec85815_3236_1_622) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_960 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_3236_1_202 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_173 P) ec85815_3236_1_103) ec85815_3236_1_517 ec85815_3236_1_622 (ec85815_3236_1_1117 P C f)

omit hf hc in
theorem ec85815_3236_1_1138 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (ec85815_3236_1_42 P) ec85815_3236_1_400 → @LE.le.{0} Real Real.instLE (ec85815_3236_1_94 P) (ec85815_3236_1_42 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_497 ec85815_3236_1_400) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_968 P C f (ec85815_3236_1_94 P) (ec85815_3236_1_42 P) ec85815_3236_1_497 ec85815_3236_1_400 (ec85815_3236_1_1123 P C f)

omit hf hc in
theorem ec85815_3236_1_1142 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real ec85815_3236_1_240 ec85815_3236_1_33 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_539 ec85815_3236_1_534) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1050 P C f (ec85815_3236_1_1058 P C f)

omit hf hc in
theorem ec85815_3236_1_1143 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_539 ec85815_3236_1_534) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1142 P C f ec85815_3236_1_345

omit hf hc in
theorem ec85815_3236_1_1156 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 6597069761622834431)) ec85815_3236_1_731) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_731 Bool.false (nat_lit 6597069761622834431) (ec85815_3236_1_1143 P C f)

omit hf hc in
theorem ec85815_3236_1_1168 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_821 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_737 ec85815_3236_1_821) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_737 ec85815_3236_1_821 Bool.false Bool.false (ec85815_3236_1_1156 P C f)

omit hf hc in
theorem ec85815_3236_1_1183 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real ec85815_3236_1_33 ec85815_3236_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_744 ec85815_3236_1_540) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1091 P C f (ec85815_3236_1_1040 P C f)

omit hf hc in
theorem ec85815_3236_1_1184 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_744 ec85815_3236_1_540) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1183 P C f ec85815_3236_1_140

omit hf hc in
theorem ec85815_3236_1_1188 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_101 P C)) ec85815_3236_1_478 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_187 f) (ec85815_3236_1_101 P C))) (Nat.add ec85815_3236_1_472 ec85815_3236_1_478) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_966 P C f (ec85815_3236_1_187 f) (ec85815_3236_1_101 P C) ec85815_3236_1_472 ec85815_3236_1_478 (ec85815_3236_1_1172 P C f)

omit hf hc in
theorem ec85815_3236_1_1199 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 6597069761622834431)) ec85815_3236_1_819) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_819 Bool.false (nat_lit 6597069761622834431) (ec85815_3236_1_1184 P C f)

omit hf hc in
theorem ec85815_3236_1_1206 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (ec85815_3236_1_224 P) ec85815_3236_1_482 → @LT.lt.{0} Real Real.instLT (ec85815_3236_1_262 P C f) (ec85815_3236_1_224 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_462 ec85815_3236_1_482) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_960 P C f (ec85815_3236_1_262 P C f) (ec85815_3236_1_224 P) ec85815_3236_1_462 ec85815_3236_1_482 (ec85815_3236_1_1194 P C f)

omit hf hc in
theorem ec85815_3236_1_1265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_537 ec85815_3236_1_498) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1254 P C f (ec85815_3236_1_976 P)

omit hf hc in
theorem ec85815_3236_1_1279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 6597069761622834431)) ec85815_3236_1_725) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_725 Bool.false (nat_lit 6597069761622834431) (ec85815_3236_1_1265 P C f)

omit hf hc in
theorem ec85815_3236_1_1304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_3236_1_205 P))) (Nat.mul (nat_lit 65536) ec85815_3236_1_391) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_967 P C f (ec85815_3236_1_205 P) ec85815_3236_1_391 (nat_lit 65536) (ec85815_3236_1_1293 P C f)

omit hf hc in
theorem ec85815_3236_1_1315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_188 P) ec85815_3236_1_103) ec85815_3236_1_588 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_3236_1_205 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_188 P) ec85815_3236_1_103) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_401 ec85815_3236_1_588) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_960 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_3236_1_205 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_188 P) ec85815_3236_1_103) ec85815_3236_1_401 ec85815_3236_1_588 (ec85815_3236_1_1304 P C f)

omit hf hc in
theorem ec85815_3236_1_1336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_3236_1_199)) (Nat.mul (nat_lit 594) ec85815_3236_1_366) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_967 P C f ec85815_3236_1_199 ec85815_3236_1_366 (nat_lit 594) (ec85815_3236_1_1323 P C f)

omit hf hc in
theorem ec85815_3236_1_1338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) ec85815_3236_1_36 ec85815_3236_1_547 → @Eq.{1} Real ec85815_3236_1_36 ec85815_3236_1_199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_366 ec85815_3236_1_547) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_964 P C f ec85815_3236_1_199 ec85815_3236_1_36 ec85815_3236_1_366 ec85815_3236_1_547 (ec85815_3236_1_1323 P C f)

omit hf hc in
theorem ec85815_3236_1_1346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_3236_1_62)) (Nat.mul (nat_lit 69) ec85815_3236_1_358) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_967 P C f ec85815_3236_1_62 ec85815_3236_1_358 (nat_lit 69) (ec85815_3236_1_1335 P C f)

omit hf hc in
theorem ec85815_3236_1_1347 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) ec85815_3236_1_64 ec85815_3236_1_563 → @LE.le.{0} Real Real.instLE ec85815_3236_1_215 ec85815_3236_1_64 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_370 ec85815_3236_1_563) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_968 P C f ec85815_3236_1_215 ec85815_3236_1_64 ec85815_3236_1_370 ec85815_3236_1_563 (ec85815_3236_1_1336 P C f)

omit hf hc in
theorem ec85815_3236_1_1351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) ec85815_3236_1_214 ec85815_3236_1_369 → @LT.lt.{0} Real Real.instLT ec85815_3236_1_104 ec85815_3236_1_214 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_364 ec85815_3236_1_369) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_960 P C f ec85815_3236_1_104 ec85815_3236_1_214 ec85815_3236_1_364 ec85815_3236_1_369 (ec85815_3236_1_1346 P C f)

omit hf hc in
theorem ec85815_3236_1_1374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_597 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_376 ec85815_3236_1_597) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_376 ec85815_3236_1_597 Bool.true Bool.true (ec85815_3236_1_1364 P C f)

omit hf hc in
theorem ec85815_3236_1_1375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_720 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_713 ec85815_3236_1_720) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_713 ec85815_3236_1_720 Bool.false Bool.true (ec85815_3236_1_1365 P C f hf)

omit hf hc in
theorem ec85815_3236_1_1381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LE.le.{0} Real Real.instLE ec85815_3236_1_215 ec85815_3236_1_64 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_370 ec85815_3236_1_563) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1347 P C f (ec85815_3236_1_961 P C f ec85815_3236_1_31 ec85815_3236_1_557 (nat_lit 256) (ec85815_3236_1_959 P C f ec85815_3236_1_337 ec85815_3236_1_31 (ec85815_3236_1_934 P C f) (ec85815_3236_1_955 P C f)))

omit hf hc in
theorem ec85815_3236_1_1382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_370 ec85815_3236_1_563) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1381 P C f ec85815_3236_1_146

omit hf hc in
theorem ec85815_3236_1_1392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 154618822538035181)) ec85815_3236_1_701) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_701 Bool.false (nat_lit 154618822538035181) (ec85815_3236_1_1382 P C f)

omit hf hc in
theorem ec85815_3236_1_1394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real ec85815_3236_1_36 ec85815_3236_1_199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_366 ec85815_3236_1_547) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1338 P C f (ec85815_3236_1_959 P C f ec85815_3236_1_304 ec85815_3236_1_36 (ec85815_3236_1_926 P C f) (ec85815_3236_1_1031 P C f))

omit hf hc in
theorem ec85815_3236_1_1395 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_366 ec85815_3236_1_547) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1394 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit hf hc in
theorem ec85815_3236_1_1396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LT.lt.{0} Real Real.instLT (ec85815_3236_1_262 P C f) (ec85815_3236_1_224 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_462 ec85815_3236_1_482) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1206 P C f (ec85815_3236_1_1141 P C f)

omit hf hc in
theorem ec85815_3236_1_1398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_187 f) (ec85815_3236_1_101 P C))) (Nat.add ec85815_3236_1_472 ec85815_3236_1_478) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1188 P C f (ec85815_3236_1_1160 P C f)

omit hf hc in
theorem ec85815_3236_1_1400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_729 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_706 ec85815_3236_1_729) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_706 ec85815_3236_1_729 Bool.false Bool.false (ec85815_3236_1_1392 P C f)

omit hf hc in
theorem ec85815_3236_1_1402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 39582418569737006591)) ec85815_3236_1_686) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_686 Bool.false (nat_lit 39582418569737006591) (ec85815_3236_1_1395 P C f)

omit hf hc in
theorem ec85815_3236_1_1405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_957 P C f) (ec85815_3236_1_262 P C f) ec85815_3236_1_459 → @Eq.{1} Real (ec85815_3236_1_262 P C f) (ec85815_3236_1_246 P C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_697 ec85815_3236_1_459) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_964 P C f (ec85815_3236_1_246 P C f) (ec85815_3236_1_262 P C f) ec85815_3236_1_697 ec85815_3236_1_459 (ec85815_3236_1_1398 P C f)

omit hf hc in
theorem ec85815_3236_1_1410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_754 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_692 ec85815_3236_1_754) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_692 ec85815_3236_1_754 Bool.false Bool.false (ec85815_3236_1_1402 P C f)

omit hf hc in
theorem ec85815_3236_1_1412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_737 ec85815_3236_1_821) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1168 P C f (ec85815_3236_1_1199 P C f)

omit hf hc in
theorem ec85815_3236_1_1418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 33554431)) ec85815_3236_1_685) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_685 Bool.false (nat_lit 33554431) (ec85815_3236_1_1415 P C f)

omit hf hc in
theorem ec85815_3236_1_1426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_840 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_691 ec85815_3236_1_840) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_691 ec85815_3236_1_840 Bool.false Bool.true (ec85815_3236_1_1418 P C f)

omit hf hc in
theorem ec85815_3236_1_1433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LE.le.{0} Real Real.instLE (ec85815_3236_1_94 P) (ec85815_3236_1_42 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_497 ec85815_3236_1_400) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1138 P C f (ec85815_3236_1_1283 P C f)

omit hf hc in
theorem ec85815_3236_1_1440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 255)) ec85815_3236_1_677) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_677 Bool.false (nat_lit 255) (ec85815_3236_1_1432 P C f)

omit hf hc in
theorem ec85815_3236_1_1445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_881 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_684 ec85815_3236_1_881) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_684 ec85815_3236_1_881 Bool.false Bool.false (ec85815_3236_1_1430 P C f)

omit hf hc in
theorem ec85815_3236_1_1446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_497 ec85815_3236_1_400) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1433 P C f (ec85815_3236_1_977 P)

omit hf hc in
theorem ec85815_3236_1_1449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_726 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_682 ec85815_3236_1_726) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_682 ec85815_3236_1_726 Bool.false Bool.true (ec85815_3236_1_1440 P C f)

omit hf hc in
theorem ec85815_3236_1_1451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 6597069761622835199)) ec85815_3236_1_673) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_673 Bool.false (nat_lit 6597069761622835199) (ec85815_3236_1_1446 P C f)

omit hf hc in
theorem ec85815_3236_1_1467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_692 ec85815_3236_1_754) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1410 P C f (ec85815_3236_1_1063 P C f)

omit hf hc in
theorem ec85815_3236_1_1477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_847 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_852 ec85815_3236_1_847) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_852 ec85815_3236_1_847 Bool.false Bool.false (ec85815_3236_1_1467 P C f)

omit hf hc in
theorem ec85815_3236_1_1496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_803 ec85815_3236_1_616) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1490 P C f m ν (ec85815_3236_1_985 P)

omit hf hc in
theorem ec85815_3236_1_1524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_3236_1_262 P C f) (ec85815_3236_1_246 P C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_697 ec85815_3236_1_459) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1405 P C f (ec85815_3236_1_1193 P C f)

omit hf hc in
theorem ec85815_3236_1_1526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_697 ec85815_3236_1_459) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_1524 P C f (ec85815_3236_1_257 P C f (ec85815_3236_1_773 P C f hf))

omit hf hc in
theorem ec85815_3236_1_1533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 255)) ec85815_3236_1_783) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_783 Bool.false (nat_lit 255) (ec85815_3236_1_1526 P C f hf)

omit hf hc in
theorem ec85815_3236_1_1548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_706 ec85815_3236_1_729) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1400 P C f (ec85815_3236_1_1279 P C f)

omit hf hc in
theorem ec85815_3236_1_1549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LT.lt.{0} Real Real.instLT ec85815_3236_1_104 ec85815_3236_1_214 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_364 ec85815_3236_1_369) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1351 P C f (ec85815_3236_1_1337 P C f)

omit hf hc in
theorem ec85815_3236_1_1550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_364 ec85815_3236_1_369) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1549 P C f OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit hf hc in
theorem ec85815_3236_1_1555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 1314259991573299046)) ec85815_3236_1_592) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_592 Bool.true (nat_lit 1314259991573299046) (ec85815_3236_1_1550 P C f)

omit hf hc in
theorem ec85815_3236_1_1578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_3236_1_202 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_173 P) ec85815_3236_1_103) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_517 ec85815_3236_1_622) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1128 P C f (ec85815_3236_1_1514 P C f)

omit hf hc in
theorem ec85815_3236_1_1579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_517 ec85815_3236_1_622) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1578 P C f ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_3236_1_173 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec85815_3236_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1)

omit hf hc in
theorem ec85815_3236_1_1585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 255)) ec85815_3236_1_764) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_764 Bool.true (nat_lit 255) (ec85815_3236_1_1579 P C f)

omit hf hc in
theorem ec85815_3236_1_1590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_680 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_768 ec85815_3236_1_680) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_768 ec85815_3236_1_680 Bool.true Bool.false (ec85815_3236_1_1585 P C f)

omit hf hc in
theorem ec85815_3236_1_1622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_684 ec85815_3236_1_881) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1445 P C f (ec85815_3236_1_1412 P C f)

omit hf hc in
theorem ec85815_3236_1_1627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_905 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_900 ec85815_3236_1_905) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_900 ec85815_3236_1_905 Bool.false Bool.false (ec85815_3236_1_1622 P C f)

omit hf hc in
theorem ec85815_3236_1_1649 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_3236_1_205 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_188 P) ec85815_3236_1_103) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_401 ec85815_3236_1_588) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1315 P C f (ec85815_3236_1_1542 P C f)

omit hf hc in
theorem ec85815_3236_1_1650 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_401 ec85815_3236_1_588) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1649 P C f ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_3236_1_188 P)).2.1 (ec85815_3236_1_38 P ec85815_3236_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1)

omit hf hc in
theorem ec85815_3236_1_1651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.mul (Nat.succ (nat_lit 335544319743)) ec85815_3236_1_724) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_962 P C f ec85815_3236_1_724 Bool.true (nat_lit 335544319743) (ec85815_3236_1_1650 P C f)

omit hf hc in
theorem ec85815_3236_1_1664 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_376 ec85815_3236_1_597) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1374 P C f (ec85815_3236_1_1555 P C f)

omit hf hc in
theorem ec85815_3236_1_1686 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_852 ec85815_3236_1_847) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1477 P C f (ec85815_3236_1_1548 P C f)

omit hf hc in
theorem ec85815_3236_1_1692 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_768 ec85815_3236_1_680) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1590 P C f (ec85815_3236_1_1451 P C f)

omit hf hc in
theorem ec85815_3236_1_1695 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_865 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_853 ec85815_3236_1_865) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_853 ec85815_3236_1_865 Bool.true Bool.true (ec85815_3236_1_1692 P C f)

omit hf hc in
theorem ec85815_3236_1_1711 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_713 ec85815_3236_1_720) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_1375 P C f hf (ec85815_3236_1_1664 P C f)

omit hf hc in
theorem ec85815_3236_1_1716 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_859 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_844 ec85815_3236_1_859) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_844 ec85815_3236_1_859 Bool.true Bool.false (ec85815_3236_1_1711 P C f hf)

omit hf hc in
theorem ec85815_3236_1_1719 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_682 ec85815_3236_1_726) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1449 P C f (ec85815_3236_1_1651 P C f)

omit hf hc in
theorem ec85815_3236_1_1720 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_780 ec85815_3236_1_548) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_1710 P C f m ν ((ec85815_3236_1_579 P f).2.2.2.2.2.2.2.2.2.2.1 (ec85815_3236_1_1036 P f hf))

omit hf hc in
theorem ec85815_3236_1_1721 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_3236_1_836) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_1008 P C f m ν ec85815_3236_1_836 Bool.false (nat_lit 12799) (ec85815_3236_1_1720 P C f m ν hf)

omit hf hc in
theorem ec85815_3236_1_1722 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) ec85815_3236_1_888 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_838 ec85815_3236_1_888) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_1016 P C f m ν ec85815_3236_1_838 ec85815_3236_1_888 Bool.false Bool.true (ec85815_3236_1_1721 P C f m ν hf)

omit hf hc in
theorem ec85815_3236_1_1751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_748 ec85815_3236_1_545) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ ec85815_3236_1_1747 P C f m ν (ec85815_3236_1_1070 P C f m ν hf hc)

omit hf hc in
theorem ec85815_3236_1_1752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_691 ec85815_3236_1_840) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1426 P C f (ec85815_3236_1_1719 P C f)

omit hf hc in
theorem ec85815_3236_1_1753 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_3236_1_822) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ ec85815_3236_1_1008 P C f m ν ec85815_3236_1_822 Bool.false (nat_lit 12799) (ec85815_3236_1_1751 P C f m ν hf hc)

omit hf hc in
theorem ec85815_3236_1_1754 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_910 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_880 ec85815_3236_1_910) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_880 ec85815_3236_1_910 Bool.true Bool.true (ec85815_3236_1_1752 P C f)

omit hf hc in
theorem ec85815_3236_1_1758 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_900 ec85815_3236_1_905) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_1627 P C f (ec85815_3236_1_1686 P C f)

omit hf hc in
theorem ec85815_3236_1_1762 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_972 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_980 ec85815_3236_1_972) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_980 ec85815_3236_1_972 Bool.false Bool.true (ec85815_3236_1_1758 P C f)

omit hf hc in
theorem ec85815_3236_1_1787 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_844 ec85815_3236_1_859) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_1716 P C f hf (ec85815_3236_1_1750 P C f)

omit hf hc in
theorem ec85815_3236_1_1788 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_953 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_907 ec85815_3236_1_953) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_907 ec85815_3236_1_953 Bool.true Bool.false (ec85815_3236_1_1787 P C f hf)

omit hf hc in
theorem ec85815_3236_1_1801 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_907 ec85815_3236_1_953) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_1788 P C f hf (ec85815_3236_1_1786 P C f)

omit hf hc in
theorem ec85815_3236_1_1802 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) ec85815_3236_1_1021 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_957 P C f) (Nat.add ec85815_3236_1_995 ec85815_3236_1_1021) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_963 P C f ec85815_3236_1_995 ec85815_3236_1_1021 Bool.true Bool.true (ec85815_3236_1_1801 P C f hf)

omit hf hc in
theorem ec85815_3236_1_1815 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → Not (@LE.le.{0} Real Real.instLE (ec85815_3236_1_211 P) (ec85815_3236_1_253 P C f)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (h : Not (@LE.le.{0} Real Real.instLE (ec85815_3236_1_211 P) (ec85815_3236_1_253 P C f))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1337128461708882217980) ec85815_3236_1_341 (ec85815_3236_1_952 P C f) (Nat.add ec85815_3236_1_995 ec85815_3236_1_1021) (ec85815_3236_1_1802 P C f hf (ec85815_3236_1_1762 P C f (ec85815_3236_1_1754 P C f (ec85815_3236_1_1695 P C f (ec85815_3236_1_963 P C f ec85815_3236_1_704 ec85815_3236_1_787 Bool.true Bool.false (ec85815_3236_1_962 P C f ec85815_3236_1_699 Bool.true (nat_lit 255) (ec85815_3236_1_1396 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec85815_3236_1_1814 P C f) (ec85815_3236_1_211 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec85815_3236_1_211 P) (ec85815_3236_1_1814 P C f) h) (ec85815_3236_1_773 P C f hf)))) (ec85815_3236_1_1533 P C f hf)))))) (@Eq.refl.{1} Bool Bool.true)

omit hf hc in
theorem ec85815_3236_1_1816 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LE.le.{0} Real Real.instLE (ec85815_3236_1_211 P) (ec85815_3236_1_253 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec85815_3236_1_211 P) (ec85815_3236_1_253 P C f)) (ec85815_3236_1_1815 P C f hf)

omit hf hc in
theorem ec85815_3236_1_1819 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ν) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) (@Nat.cast.{0} Real Real.instNatCast (ec85815_3236_1_29 P C))) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 4) (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@Nat.cast.{0} Real Real.instNatCast (ec85815_3236_1_29 P C))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (ec85815_3236_1_168 f)) (ec85815_3236_1_28 P)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast m) (@Nat.cast.{0} Real Real.instNatCast ν))) → OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec85815_3236_1_28 P) (ec85815_3236_1_168 f) (ec85815_3236_1_29 P C) m ν :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_1811 P C f m ν hf (ec85815_3236_1_1816 P C f hf)

omit hf hc in
theorem ec85815_3236_1_1820 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 4) (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@Nat.cast.{0} Real Real.instNatCast (ec85815_3236_1_29 P C))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (ec85815_3236_1_168 f)) (ec85815_3236_1_28 P)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast m) (@Nat.cast.{0} Real Real.instNatCast ν))) → OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec85815_3236_1_28 P) (ec85815_3236_1_168 f) (ec85815_3236_1_29 P C) m ν :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ ec85815_3236_1_1819 P C f m ν hf (@And.right (@LE.le.{0} Real Real.instLE (ec85815_3236_1_120 (ec85815_3236_1_253 P C f) ec85815_3236_1_178) (ec85815_3236_1_30 ν)) (@LE.le.{0} Real Real.instLE (ec85815_3236_1_30 ν) (ec85815_3236_1_253 P C f)) (@And.right (@LE.le.{0} Real Real.instLE (ec85815_3236_1_34 m) (ec85815_3236_1_120 (@OfNat.ofNat.{0} Real (nat_lit 20) (@instOfNatAtLeastTwo.{0} Real (nat_lit 20) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 19) (instOfNatNat (nat_lit 19))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 18) (instOfNatNat (nat_lit 18))))))) (ec85815_3236_1_169 f))) (And (@LE.le.{0} Real Real.instLE (ec85815_3236_1_120 (ec85815_3236_1_253 P C f) ec85815_3236_1_178) (ec85815_3236_1_30 ν)) (@LE.le.{0} Real Real.instLE (ec85815_3236_1_30 ν) (ec85815_3236_1_253 P C f))) (@And.right (@LE.le.{0} Real Real.instLE (ec85815_3236_1_120 ec85815_3236_1_175 (ec85815_3236_1_169 f)) (ec85815_3236_1_34 m)) (And (@LE.le.{0} Real Real.instLE (ec85815_3236_1_34 m) (ec85815_3236_1_120 (@OfNat.ofNat.{0} Real (nat_lit 20) (@instOfNatAtLeastTwo.{0} Real (nat_lit 20) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 19) (instOfNatNat (nat_lit 19))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 18) (instOfNatNat (nat_lit 18))))))) (ec85815_3236_1_169 f))) (And (@LE.le.{0} Real Real.instLE (ec85815_3236_1_120 (ec85815_3236_1_253 P C f) ec85815_3236_1_178) (ec85815_3236_1_30 ν)) (@LE.le.{0} Real Real.instLE (ec85815_3236_1_30 ν) (ec85815_3236_1_253 P C f)))) hc)))

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_106 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_69

omit hf hc in
theorem ec85815_4452_1_135 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (y a b c : Real), @Eq.{1} Real (ec85815_4452_1_119 P C) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_119 P C) y) c :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec85815_4452_1_119 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_138 :
    Nat :=
  ec85815_4452_1_106 (nat_lit 1)

omit hf hc in
theorem ec85815_4452_1_145 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) ec85815_4452_1_69) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec85815_4452_1_69 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec85815_4452_1_69 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4004) ec85815_4452_1_69

omit hf hc in
theorem ec85815_4452_1_153 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) ec85815_4452_1_69) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec85815_4452_1_69 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec85815_4452_1_69 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4004) ec85815_4452_1_69

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_219 :
    Nat :=
  ec85815_4452_1_106 ec85815_4452_1_43

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_249 :
    Nat :=
  Nat.mul (nat_lit 1000) ec85815_4452_1_138

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_304 :
    Nat :=
  Nat.mul (nat_lit 1000) ec85815_4452_1_219

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


