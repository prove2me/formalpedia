-- Prove2me | Definitions.hex_75.hex_13.Def_OAIQ844VE487
-- name    : OAIQ844VE487
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T02:24:36.434026+00:00
-- url     : https://prove2.me/theorems/751341ca-3510-5e21-8580-09b2b7d56a18
-- title:
--   Definitions bundle OAIQ844VE487 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 396 declarations of OpenAI's Lean: 340 definitions and 56 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1028`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1029`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1030`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1031`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1032`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1033`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1034`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1035`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1036`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1037`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1038`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1040`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1041`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1042`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1045`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1046`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1047`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1049`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1050`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1051`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1052`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1054`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1055`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1056`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1057`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1058`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1059`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1060`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1061`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1062`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1063`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1064`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1065`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1066`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1067`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1068`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_1069`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_722`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_723`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_729` and 300 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE484` and `OAIQ844VE485` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE490`, `OAIQ844VE491`, `OAIQ844VE492`, `OAIQ844VE493`, `OAIQ844VE494` and `OAIQ844VE495`.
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
import Definitions.hex_ec.hex_17.Def_OAIQ844VE484
import Definitions.hex_94.hex_f0.Def_OAIQ844VE485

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
theorem ec85815_4452_1_346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec85815_4452_1_111 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_119 P C) ec85815_4452_1_111) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_119 P C) c) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_4452_1_180 P C ec85815_4452_1_111

omit hf hc in
theorem ec85815_4452_1_373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_26 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_4452_1_26 P) ec85815_4452_1_88)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_4452_1_26 P) ec85815_4452_1_88)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_4452_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_26 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_26 P) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_26 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_4452_1_26 P) ec85815_4452_1_88) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec85815_4452_1_26 P) ec85815_4452_1_88 (@Eq.refl.{1} Bool Bool.true)).2

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_459 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_456

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_461 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_456

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_473 :
    Nat :=
  ec85815_4452_1_461 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_484 :
    Nat :=
  ec85815_4452_1_459 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_485 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_477

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_486 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_477

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_493 :
    Nat :=
  ec85815_4452_1_485 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_495 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4452_1_484

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_503 :
    Nat :=
  ec85815_4452_1_486 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_504 :
    Nat :=
  ec85815_4452_1_459 ec85815_4452_1_3

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_509 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec85815_4452_1_484

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_511 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec85815_4452_1_473

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_512 :
    Nat :=
  ec85815_4452_1_461 ec85815_4452_1_3

omit hf hc in
theorem ec85815_4452_1_515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_413 f) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_119 P C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_413 f) (ec85815_4452_1_119 P C))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_413 f) → @LT.lt.{0} Real Real.instLT (ec85815_4452_1_119 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_413 f) (ec85815_4452_1_119 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_4452_1_413 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_119 P C) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_413 f) (ec85815_4452_1_119 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_4452_1_413 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec85815_4452_1_119 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_413 f) (ec85815_4452_1_119 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_413 f) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_119 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_413 f) (ec85815_4452_1_119 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_413 f) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_119 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_413 f) (ec85815_4452_1_119 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4452_1_413 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_119 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_413 f) (ec85815_4452_1_119 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4452_1_413 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_119 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_413 f) (ec85815_4452_1_119 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_413 f) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_413 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_413 f) (ec85815_4452_1_119 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_119 P C) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_119 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_413 f) (ec85815_4452_1_119 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_413 f) (ec85815_4452_1_119 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_413 f) (ec85815_4452_1_119 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_413 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_119 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_413 f) (ec85815_4452_1_119 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_413 f) (ec85815_4452_1_119 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_413 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_119 P C)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_4452_1_413 f) (ec85815_4452_1_119 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_520 :
    Nat :=
  Nat.mul (nat_lit 70) ec85815_4452_1_493

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_523 :
    Nat :=
  ec85815_4452_1_485 ec85815_4452_1_29

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_524 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4452_1_493

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_526 :
    Nat :=
  ec85815_4452_1_486 ec85815_4452_1_29

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_529 :
    Nat :=
  ec85815_4452_1_459 ec85815_4452_1_74

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_531 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec85815_4452_1_503

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_532 :
    Nat :=
  ec85815_4452_1_461 ec85815_4452_1_74

omit hf hc in
theorem ec85815_4452_1_537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec85815_4452_1_464) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec85815_4452_1_464 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_544 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 241785163922925834940186623)) ec85815_4452_1_495

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_549 :
    Nat :=
  ec85815_4452_1_459 ec85815_4452_1_158

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_550 :
    Nat :=
  ec85815_4452_1_461 ec85815_4452_1_158

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_555 :
    Nat :=
  ec85815_4452_1_485 ec85815_4452_1_90

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_558 :
    Nat :=
  ec85815_4452_1_486 ec85815_4452_1_90

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_565 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_556

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_566 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 181700429126039083417529)) ec85815_4452_1_524

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_570 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_556

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_571 :
    Nat :=
  ec85815_4452_1_565 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_573 :
    Nat :=
  ec85815_4452_1_461 ec85815_4452_1_237

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_574 :
    Nat :=
  ec85815_4452_1_486 ec85815_4452_1_130

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_575 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_4452_1_555

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_584 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_4452_1_558

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_585 :
    Nat :=
  ec85815_4452_1_485 ec85815_4452_1_130

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_587 :
    Nat :=
  ec85815_4452_1_459 ec85815_4452_1_237

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_589 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_4452_1_550

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_590 :
    Nat :=
  ec85815_4452_1_570 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_599 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_4452_1_571

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_601 :
    Nat :=
  ec85815_4452_1_459 ec85815_4452_1_322

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_604 :
    Nat :=
  ec85815_4452_1_485 ec85815_4452_1_216

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_609 :
    Nat :=
  ec85815_4452_1_486 ec85815_4452_1_216

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_611 :
    Nat :=
  ec85815_4452_1_461 ec85815_4452_1_322

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_612 :
    Nat :=
  ec85815_4452_1_570 ec85815_4452_1_19

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_613 :
    Nat :=
  ec85815_4452_1_565 ec85815_4452_1_19

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_614 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4452_1_571

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_615 :
    Nat :=
  Nat.mul (nat_lit 70) ec85815_4452_1_571

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_616 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec85815_4452_1_571

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_622 :
    Nat :=
  ec85815_4452_1_565 ec85815_4452_1_82

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_626 :
    Nat :=
  ec85815_4452_1_570 ec85815_4452_1_82

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_628 :
    Nat :=
  ec85815_4452_1_461 ec85815_4452_1_341

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_631 :
    Nat :=
  ec85815_4452_1_486 ec85815_4452_1_317

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_632 :
    Nat :=
  ec85815_4452_1_459 ec85815_4452_1_341

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_633 :
    Nat :=
  ec85815_4452_1_485 ec85815_4452_1_317

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_634 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_4452_1_611

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_641 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 48357032784585166988028149159)) ec85815_4452_1_614

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_643 :
    Nat :=
  ec85815_4452_1_570 ec85815_4452_1_136

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_644 :
    Nat :=
  ec85815_4452_1_461 ec85815_4452_1_396

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_648 :
    Nat :=
  Nat.mul (nat_lit 1) ec85815_4452_1_622

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_650 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_4452_1_626

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_653 :
    Nat :=
  ec85815_4452_1_485 ec85815_4452_1_361

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_655 :
    Nat :=
  ec85815_4452_1_459 ec85815_4452_1_396

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_656 :
    Nat :=
  ec85815_4452_1_486 ec85815_4452_1_361

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_662 :
    Nat :=
  ec85815_4452_1_570 ec85815_4452_1_224

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_663 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_4452_1_656

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_664 :
    Nat :=
  Nat.mul (nat_lit 3) ec85815_4452_1_653

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_666 :
    Nat :=
  ec85815_4452_1_565 ec85815_4452_1_224

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_669 :
    Nat :=
  ec85815_4452_1_461 ec85815_4452_1_411

omit hf hc in
theorem ec85815_4452_1_670 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec85815_4452_1_86 (ec85815_4452_1_598 P) ec85815_4452_1_86 (ec85815_4452_1_598 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec85815_4452_1_86 (ec85815_4452_1_598 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_671 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_4452_1_644

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_672 :
    Nat :=
  ec85815_4452_1_485 ec85815_4452_1_382

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_673 :
    Nat :=
  ec85815_4452_1_459 ec85815_4452_1_411

omit hf hc in
theorem ec85815_4452_1_676 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec85815_4452_1_86 (ec85815_4452_1_598 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec85815_4452_1_86 (ec85815_4452_1_598 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_86 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec85815_4452_1_86 (ec85815_4452_1_598 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_677 :
    Nat :=
  ec85815_4452_1_486 ec85815_4452_1_382

omit hf hc in
theorem ec85815_4452_1_678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec85815_4452_1_86 (ec85815_4452_1_598 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec85815_4452_1_86 (ec85815_4452_1_598 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_86 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec85815_4452_1_86 (ec85815_4452_1_598 P)

omit hf hc in
theorem ec85815_4452_1_684 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_667 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_667 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_667 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_4452_1_667 P)

omit hf hc in
theorem ec85815_4452_1_686 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_667 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_667 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_667 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4452_1_667 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_691 :
    Nat :=
  ec85815_4452_1_485 ec85815_4452_1_409

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_692 :
    Nat :=
  ec85815_4452_1_459 ec85815_4452_1_418

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_694 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_4452_1_662

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_697 :
    Nat :=
  ec85815_4452_1_565 ec85815_4452_1_293

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_698 :
    Nat :=
  ec85815_4452_1_486 ec85815_4452_1_409

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_700 :
    Nat :=
  ec85815_4452_1_570 ec85815_4452_1_293

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_703 :
    Nat :=
  Nat.mul (nat_lit 4) ec85815_4452_1_669

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_710 :
    Nat :=
  ec85815_4452_1_570 ec85815_4452_1_355

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_711 :
    Nat :=
  ec85815_4452_1_485 ec85815_4452_1_430

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_712 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_4452_1_700

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_713 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_4452_1_698

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_717 :
    Nat :=
  ec85815_4452_1_486 ec85815_4452_1_430

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_718 :
    Nat :=
  ec85815_4452_1_565 ec85815_4452_1_355

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_735 :
    Nat :=
  ec85815_4452_1_486 ec85815_4452_1_452

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_736 :
    Nat :=
  ec85815_4452_1_565 ec85815_4452_1_388

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_737 :
    Nat :=
  ec85815_4452_1_570 ec85815_4452_1_388

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_738 :
    Nat :=
  ec85815_4452_1_485 ec85815_4452_1_452

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_746 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_4452_1_737

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_748 :
    Nat :=
  ec85815_4452_1_565 ec85815_4452_1_401

omit hf hc in
theorem ec85815_4452_1_749 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec85815_4452_1_70 (ec85815_4452_1_682 P) ec85815_4452_1_70 (ec85815_4452_1_682 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec85815_4452_1_70 (ec85815_4452_1_682 P)

omit hf hc in
theorem ec85815_4452_1_751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec85815_4452_1_70 (ec85815_4452_1_682 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec85815_4452_1_70 (ec85815_4452_1_682 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_70 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec85815_4452_1_70 (ec85815_4452_1_682 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_753 :
    Nat :=
  ec85815_4452_1_570 ec85815_4452_1_401

omit hf hc in
theorem ec85815_4452_1_756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec85815_4452_1_70 (ec85815_4452_1_682 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec85815_4452_1_70 (ec85815_4452_1_682 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_70 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec85815_4452_1_70 (ec85815_4452_1_682 P)

omit hf hc in
theorem ec85815_4452_1_764 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_4452_1_78 ec85815_4452_1_702 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_4452_1_78 ec85815_4452_1_702) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_78 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec85815_4452_1_78 ec85815_4452_1_702

omit hf hc in
theorem ec85815_4452_1_766 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_758 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_4452_1_758 P)

omit hf hc in
theorem ec85815_4452_1_767 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_4452_1_78 ec85815_4452_1_702 ec85815_4452_1_78 ec85815_4452_1_702 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec85815_4452_1_78 ec85815_4452_1_702

omit hf hc in
theorem ec85815_4452_1_770 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_758 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_758 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_758 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4452_1_758 P)

omit hf hc in
theorem ec85815_4452_1_771 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_4452_1_78 ec85815_4452_1_702 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_4452_1_78 ec85815_4452_1_702) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_78 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec85815_4452_1_78 ec85815_4452_1_702

omit hf hc in
theorem ec85815_4452_1_772 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_758 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4452_1_758 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_776 :
    Nat :=
  Nat.mul (nat_lit 4) ec85815_4452_1_753

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_779 :
    Nat :=
  ec85815_4452_1_565 ec85815_4452_1_423

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_786 :
    Nat :=
  ec85815_4452_1_565 ec85815_4452_1_451

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_790 :
    Nat :=
  ec85815_4452_1_570 ec85815_4452_1_451

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_795 :
    Nat :=
  ec85815_4452_1_565 ec85815_4452_1_471

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_797 :
    Nat :=
  Nat.add ec85815_4452_1_529 ec85815_4452_1_509

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_798 :
    Nat :=
  ec85815_4452_1_570 ec85815_4452_1_471

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_802 :
    Nat :=
  ec85815_4452_1_570 ec85815_4452_1_496

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_805 :
    Nat :=
  Nat.add ec85815_4452_1_512 ec85815_4452_1_549

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_806 :
    Nat :=
  ec85815_4452_1_565 ec85815_4452_1_496

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_821 :
    Nat :=
  ec85815_4452_1_570 ec85815_4452_1_527

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_826 :
    Nat :=
  ec85815_4452_1_565 ec85815_4452_1_527

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_832 :
    Nat :=
  Nat.add ec85815_4452_1_511 ec85815_4452_1_587

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_841 :
    Nat → Nat :=
  Nat.add ec85815_4452_1_826

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_844 :
    Nat :=
  ec85815_4452_1_22 ec85815_4452_1_805

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_851 :
    Nat :=
  Nat.add ec85815_4452_1_526 ec85815_4452_1_585

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_855 :
    Nat :=
  Nat.add ec85815_4452_1_584 ec85815_4452_1_520

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_861 :
    Nat :=
  ec85815_4452_1_38 ec85815_4452_1_832

omit hf hc in
theorem ec85815_4452_1_865 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec85815_4452_1_539 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_4452_1_539 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_4452_1_433 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))

omit hf hc in
theorem ec85815_4452_1_874 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_119 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4452_1_194 (ec85815_4452_1_119 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec85815_4452_1_194 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec85815_4452_1_194 ec85815_4452_1_111 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec85815_4452_1_68))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec85815_4452_1_68 (ec85815_4452_1_33 P C) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q_pos P C)).1

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_875 :
    Nat :=
  ec85815_4452_1_41 ec85815_4452_1_851

omit hf hc in
theorem ec85815_4452_1_876 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_854 P C f) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) D → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_854 P C f) D)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_854 P C f) → @LT.lt.{0} Real Real.instLT D (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_854 P C f) D) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_4452_1_854 P C f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) D → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_854 P C f) D) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_4452_1_854 P C f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT D (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_854 P C f) D)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_854 P C f) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) D → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_854 P C f) D)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_854 P C f) → @LE.le.{0} Real Real.instLE D (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_854 P C f) D) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4452_1_854 P C f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) D → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_854 P C f) D) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4452_1_854 P C f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE D (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_854 P C f) D)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_854 P C f) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_854 P C f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_854 P C f) D) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) D → @LE.le.{0} Real Real.instLE D (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_854 P C f) D) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_854 P C f) D) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_854 P C f) D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_854 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false D))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_854 P C f) D) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_854 P C f) D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_854 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false D))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_4452_1_854 P C f) D

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_878 :
    Nat :=
  Nat.add ec85815_4452_1_531 ec85815_4452_1_633

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_891 :
    Nat :=
  Nat.add ec85815_4452_1_671 ec85815_4452_1_504

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_892 :
    Nat :=
  Nat.add ec85815_4452_1_604 ec85815_4452_1_575

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_894 :
    Nat :=
  Nat.add ec85815_4452_1_573 ec85815_4452_1_601

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_897 :
    Nat :=
  ec85815_4452_1_40 ec85815_4452_1_878

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_906 :
    Nat :=
  Nat.add ec85815_4452_1_612 ec85815_4452_1_599

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_911 :
    Nat :=
  ec85815_4452_1_38 ec85815_4452_1_894

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_912 :
    Nat :=
  ec85815_4452_1_22 ec85815_4452_1_891

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_913 :
    Nat :=
  Nat.add ec85815_4452_1_703 ec85815_4452_1_529

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_918 :
    Nat :=
  ec85815_4452_1_35 ec85815_4452_1_906

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_921 :
    Nat :=
  Nat.add ec85815_4452_1_634 ec85815_4452_1_632

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_926 :
    Nat :=
  Nat.add ec85815_4452_1_713 ec85815_4452_1_523

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_928 :
    Nat :=
  Nat.add ec85815_4452_1_650 ec85815_4452_1_615

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_932 :
    Nat :=
  Nat.add ec85815_4452_1_631 ec85815_4452_1_653

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_934 :
    Nat :=
  Nat.add ec85815_4452_1_628 ec85815_4452_1_655

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_937 :
    Nat :=
  ec85815_4452_1_41 ec85815_4452_1_926

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_938 :
    Nat :=
  ec85815_4452_1_25 ec85815_4452_1_921

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_940 :
    Nat :=
  ec85815_4452_1_25 ec85815_4452_1_928

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_945 :
    Nat :=
  ec85815_4452_1_25 ec85815_4452_1_934

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_946 :
    Nat :=
  ec85815_4452_1_40 ec85815_4452_1_932

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_948 :
    Nat :=
  Nat.add ec85815_4452_1_643 ec85815_4452_1_666

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_949 :
    Nat :=
  Nat.add ec85815_4452_1_609 ec85815_4452_1_711

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_957 :
    Nat :=
  Nat.add ec85815_4452_1_697 ec85815_4452_1_648

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_959 :
    Nat :=
  Nat.add ec85815_4452_1_663 ec85815_4452_1_672

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_964 :
    Nat :=
  ec85815_4452_1_41 ec85815_4452_1_949

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_967 :
    Nat :=
  ec85815_4452_1_10 ec85815_4452_1_948

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_969 :
    Nat :=
  Nat.add ec85815_4452_1_677 ec85815_4452_1_691

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_972 :
    Nat :=
  Nat.add ec85815_4452_1_692 ec85815_4452_1_673

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_974 :
    Nat :=
  ec85815_4452_1_5 ec85815_4452_1_959

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_979 :
    Nat :=
  Nat.add ec85815_4452_1_613 ec85815_4452_1_779

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_981 :
    Nat :=
  ec85815_4452_1_5 ec85815_4452_1_969

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_983 :
    Nat :=
  Nat.add ec85815_4452_1_694 ec85815_4452_1_718

omit hf hc in
theorem ec85815_4452_1_984 :
    ∀ (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_4452_1_76 (ec85815_4452_1_953 f) ec85815_4452_1_76 (ec85815_4452_1_953 f) :=
  fun (f : Real) ↦ ec85815_4452_1_177 (ec85815_4452_1_953 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_985 :
    Nat :=
  Nat.add ec85815_4452_1_589 ec85815_4452_1_797

omit hf hc in
theorem ec85815_4452_1_986 :
    ∀ (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_4452_1_76 (ec85815_4452_1_953 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec85815_4452_1_76 (ec85815_4452_1_953 f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_76 d) :=
  fun (f : Real) ↦ ec85815_4452_1_176 (ec85815_4452_1_953 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_987 :
    Nat :=
  Nat.add ec85815_4452_1_735 ec85815_4452_1_664

omit hf hc in
theorem ec85815_4452_1_989 :
    ∀ (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_4452_1_76 (ec85815_4452_1_953 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec85815_4452_1_76 (ec85815_4452_1_953 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_76 d) :=
  fun (f : Real) ↦ ec85815_4452_1_129 (ec85815_4452_1_953 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_994 :
    Nat :=
  ec85815_4452_1_41 ec85815_4452_1_987

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_995 :
    Nat :=
  ec85815_4452_1_46 ec85815_4452_1_983

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_998 :
    Nat :=
  Nat.add ec85815_4452_1_717 ec85815_4452_1_738

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_999 :
    Nat :=
  Nat.add ec85815_4452_1_710 ec85815_4452_1_736

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1000 :
    Nat :=
  Nat.add ec85815_4452_1_566 ec85815_4452_1_855

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1004 :
    Nat :=
  ec85815_4452_1_841 ec85815_4452_1_616

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1007 :
    Nat :=
  ec85815_4452_1_41 ec85815_4452_1_998

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1009 :
    Nat :=
  ec85815_4452_1_46 ec85815_4452_1_999

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1029 :
    Nat :=
  Nat.add ec85815_4452_1_574 ec85815_4452_1_892

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1032 :
    Nat :=
  Nat.add ec85815_4452_1_544 ec85815_4452_1_911

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1034 :
    Nat :=
  Nat.add ec85815_4452_1_746 ec85815_4452_1_786

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1036 :
    Nat :=
  ec85815_4452_1_41 ec85815_4452_1_1029

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1041 :
    Nat :=
  ec85815_4452_1_38 ec85815_4452_1_1034

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1043 :
    Nat :=
  Nat.add ec85815_4452_1_776 ec85815_4452_1_795

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1047 :
    Nat :=
  ec85815_4452_1_841 ec85815_4452_1_748

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1050 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24)) ec85815_4452_1_1043

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1051 :
    Nat :=
  Nat.add ec85815_4452_1_790 ec85815_4452_1_806

omit hf hc in
theorem ec85815_4452_1_1058 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_85 (ec85815_4452_1_1040 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_4452_1_85 (ec85815_4452_1_1040 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_85 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4452_1_128 (ec85815_4452_1_1040 P C f)

omit hf hc in
theorem ec85815_4452_1_1059 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec85815_4452_1_86 (ec85815_4452_1_598 P) ec85815_4452_1_4 (ec85815_4452_1_492 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec85815_4452_1_86 (ec85815_4452_1_598 P) ec85815_4452_1_4 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4452_1_492 P) (ec85815_4452_1_670 P)

omit hf hc in
theorem ec85815_4452_1_1060 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_85 (ec85815_4452_1_1040 P C f) ec85815_4452_1_85 (ec85815_4452_1_1040 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4452_1_152 (ec85815_4452_1_1040 P C f)

omit hf hc in
theorem ec85815_4452_1_1061 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_85 (ec85815_4452_1_1040 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_4452_1_85 (ec85815_4452_1_1040 P C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_85 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4452_1_157 (ec85815_4452_1_1040 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1068 :
    Nat :=
  Nat.add ec85815_4452_1_532 ec85815_4452_1_972

omit hf hc in
theorem ec85815_4452_1_1072 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec85815_4452_1_69 (ec85815_4452_1_1045 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec85815_4452_1_69 (ec85815_4452_1_1045 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_69 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4452_1_175 (ec85815_4452_1_1045 P C f)

omit hf hc in
theorem ec85815_4452_1_1073 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec85815_4452_1_69 (ec85815_4452_1_1045 P C f) ec85815_4452_1_69 (ec85815_4452_1_1045 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4452_1_178 (ec85815_4452_1_1045 P C f)

omit hf hc in
theorem ec85815_4452_1_1074 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec85815_4452_1_69 (ec85815_4452_1_1045 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec85815_4452_1_69 (ec85815_4452_1_1045 P C f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_69 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4452_1_145 (ec85815_4452_1_1045 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1076 :
    Nat :=
  ec85815_4452_1_38 ec85815_4452_1_1051

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1081 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec85815_4452_1_1068

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1095 :
    Nat :=
  Nat.add ec85815_4452_1_861 ec85815_4452_1_913

omit hf hc in
theorem ec85815_4452_1_1098 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec85815_4452_1_70 (ec85815_4452_1_682 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_539 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_70 ec85815_4452_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_756 P ec85815_4452_1_7 (ec85815_4452_1_539 P) (ec85815_4452_1_164 P) (ec85815_4452_1_749 P)

omit hf hc in
theorem ec85815_4452_1_1099 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec85815_4452_1_70 (ec85815_4452_1_682 P) ec85815_4452_1_7 (ec85815_4452_1_164 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec85815_4452_1_70 (ec85815_4452_1_682 P) ec85815_4452_1_7 (ec85815_4452_1_539 P) (ec85815_4452_1_164 P) (ec85815_4452_1_749 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1101 :
    Nat :=
  Nat.add ec85815_4452_1_844 ec85815_4452_1_938

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1102 :
    Nat :=
  Nat.add ec85815_4452_1_712 ec85815_4452_1_1004

omit hf hc in
theorem ec85815_4452_1_1103 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_4452_1_78 ec85815_4452_1_702 ec85815_4452_1_23 ec85815_4452_1_321 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec85815_4452_1_78 ec85815_4452_1_702 ec85815_4452_1_23 ec85815_4452_1_507 ec85815_4452_1_321 ec85815_4452_1_767

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1105 :
    Nat :=
  Nat.add ec85815_4452_1_802 ec85815_4452_1_957

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1106 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 199)) ec85815_4452_1_1102

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1107 :
    Nat :=
  ec85815_4452_1_38 ec85815_4452_1_1105

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1109 :
    Nat :=
  Nat.add ec85815_4452_1_821 ec85815_4452_1_979

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1111 :
    Nat :=
  ec85815_4452_1_35 ec85815_4452_1_1109

omit hf hc in
theorem ec85815_4452_1_1114 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real (@Preorder.toLT.{0} Real Real.instPreorder) ec85815_4452_1_105 f :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ @LT.lt.trans_le.{0} Real Real.instPreorder ec85815_4452_1_105 (ec85815_4452_1_620 P) f (Real.exp_pos (ec85815_4452_1_606 P)) (@And.left (@LE.le.{0} Real Real.instLE (ec85815_4452_1_620 P) f) (@LE.le.{0} Real Real.instLE f (Real.exp (ec85815_4452_1_9 (ec85815_4452_1_384 P (@OfNat.ofNat.{0} Nat (nat_lit 230) (instOfNatNat (nat_lit 230))))))) hf)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1115 :
    Nat :=
  Nat.add ec85815_4452_1_981 ec85815_4452_1_875

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1125 :
    Nat :=
  Nat.add ec85815_4452_1_940 ec85815_4452_1_967

omit hf hc in
theorem ec85815_4452_1_1128 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_4452_1_94) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ (ec85815_4452_1_328 f).1 (ec85815_4452_1_1114 P f hf)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1129 :
    Nat :=
  Nat.add ec85815_4452_1_798 ec85815_4452_1_1047

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1130 :
    Nat :=
  Nat.add ec85815_4452_1_918 ec85815_4452_1_995

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1134 :
    Nat :=
  ec85815_4452_1_5 ec85815_4452_1_1129

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1144 :
    Nat :=
  Nat.add ec85815_4452_1_897 ec85815_4452_1_1036

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1147 :
    Nat :=
  Nat.add ec85815_4452_1_1007 ec85815_4452_1_937

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1150 :
    Nat :=
  Nat.add ec85815_4452_1_964 ec85815_4452_1_1000

omit hf hc in
theorem ec85815_4452_1_1158 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_4452_1_413 f)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ (ec85815_4452_1_438 f).2.1 (ec85815_4452_1_1128 P f hf)

omit hf hc in
theorem ec85815_4452_1_1159 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_4452_1_412 f)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ (ec85815_4452_1_446 f).2.1 ((ec85815_4452_1_329 f).1 (ec85815_4452_1_1114 P f hf))

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1161 :
    Nat :=
  Nat.add ec85815_4452_1_912 ec85815_4452_1_1081

omit hf hc in
theorem ec85815_4452_1_1165 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec85815_4452_1_70 (ec85815_4452_1_682 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_70 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_751 P (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec85815_4452_1_1099 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1170 :
    Nat :=
  Nat.add ec85815_4452_1_641 ec85815_4452_1_1125

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1177 :
    Nat :=
  Nat.add ec85815_4452_1_1009 ec85815_4452_1_1076

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1181 :
    Nat :=
  Nat.add ec85815_4452_1_945 ec85815_4452_1_1101

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1187 :
    Nat :=
  Nat.add ec85815_4452_1_985 ec85815_4452_1_1095

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1194 :
    Nat :=
  Nat.add ec85815_4452_1_946 ec85815_4452_1_1115

omit hf hc in
theorem ec85815_4452_1_1209 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_413 f) (ec85815_4452_1_119 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ (ec85815_4452_1_515 P C f).1 (ec85815_4452_1_1128 P f hf) (ec85815_4452_1_874 P C)

omit hf hc in
theorem ec85815_4452_1_1210 :
    ∀ (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_4452_1_76 (ec85815_4452_1_953 f) ec85815_4452_1_37 (ec85815_4452_1_516 f) :=
  fun (f : Real) ↦ ec85815_4452_1_181 (ec85815_4452_1_953 f) ec85815_4452_1_37 (ec85815_4452_1_759 f) (ec85815_4452_1_516 f) (ec85815_4452_1_984 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1214 :
    Nat :=
  Nat.add ec85815_4452_1_974 ec85815_4452_1_1147

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1217 :
    Nat :=
  Nat.add ec85815_4452_1_994 ec85815_4452_1_1144

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1236 :
    Nat :=
  Nat.add ec85815_4452_1_1134 ec85815_4452_1_1111

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1237 :
    Nat :=
  Nat.add ec85815_4452_1_1032 ec85815_4452_1_1181

omit hf hc in
theorem ec85815_4452_1_1254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_85 (ec85815_4452_1_1040 P C f) ec85815_4452_1_17 (ec85815_4452_1_895 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4452_1_141 (ec85815_4452_1_1040 P C f) ec85815_4452_1_17 (ec85815_4452_1_580 P C f) (ec85815_4452_1_895 P C f) (ec85815_4452_1_1060 P C f)

omit hf hc in
theorem ec85815_4452_1_1260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec85815_4452_1_69 (ec85815_4452_1_1045 P C f) ec85815_4452_1_43 (ec85815_4452_1_674 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4452_1_153 (ec85815_4452_1_1045 P C f) ec85815_4452_1_43 (ec85815_4452_1_854 P C f) (ec85815_4452_1_674 P C f) (ec85815_4452_1_1073 P C f)

omit hf hc in
theorem ec85815_4452_1_1269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D)

omit hf hc in
theorem ec85815_4452_1_1276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1273 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1273 P m t D) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_4452_1_1273 P m t D)

omit hf hc in
theorem ec85815_4452_1_1278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1273 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1273 P m t D) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_4452_1_1273 P m t D)

omit hf hc in
theorem ec85815_4452_1_1280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1273 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1273 P m t D) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4452_1_1273 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1282 :
    Nat :=
  Nat.add ec85815_4452_1_1177 ec85815_4452_1_1130

omit hf hc in
theorem ec85815_4452_1_1286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D)

omit hf hc in
theorem ec85815_4452_1_1287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 726801716504156333752000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 726801716504156333752000) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_477 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D)

omit hf hc in
theorem ec85815_4452_1_1292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1289 P m t D) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1289 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_4452_1_1289 P m t D)

omit hf hc in
theorem ec85815_4452_1_1296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1289 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1289 P m t D) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_4452_1_1289 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1298 :
    Nat :=
  Nat.add ec85815_4452_1_1150 ec85815_4452_1_1194

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1299 :
    Nat :=
  Nat.add ec85815_4452_1_1161 ec85815_4452_1_1187

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1301 :
    Nat :=
  Nat.add ec85815_4452_1_1041 ec85815_4452_1_1236

omit hf hc in
theorem ec85815_4452_1_1306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_755 f) (ec85815_4452_1_119 P C)) (ec85815_4452_1_935 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec85815_4452_1_755 f) (ec85815_4452_1_119 P C) (ec85815_4452_1_863 f) (ec85815_4452_1_427 P C) (ec85815_4452_1_935 P C f) (ec85815_4452_1_768 f) (ec85815_4452_1_163 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec85815_4452_1_119 P C) (ec85815_4452_1_863 f) ec85815_4452_1_111 (ec85815_4452_1_863 f) (ec85815_4452_1_870 f))

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1311 :
    Nat :=
  Nat.add ec85815_4452_1_1214 ec85815_4452_1_1217

omit hf hc in
theorem ec85815_4452_1_1316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_758 P) (Nat.add ec85815_4452_1_256 ec85815_4452_1_258) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_4452_1_758 P) (ec85815_4452_1_49 P) (ec85815_4452_1_539 P) ec85815_4452_1_256 ec85815_4452_1_258 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_4452_1_758 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4452_1_167 (nat_lit 100) (ec85815_4452_1_756 P (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec85815_4452_1_1099 P))) (ec85815_4452_1_751 P ec85815_4452_1_7 (ec85815_4452_1_539 P) (ec85815_4452_1_164 P) (ec85815_4452_1_749 P)) (ec85815_4452_1_865 P)

omit hf hc in
theorem ec85815_4452_1_1318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667974379114800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667974379114800) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_556 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D)

omit hf hc in
theorem ec85815_4452_1_1321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667974379114800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667974379114800) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_556 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D)

omit hf hc in
theorem ec85815_4452_1_1322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4452_1_1317 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1332 :
    Nat :=
  Nat.add ec85815_4452_1_1170 ec85815_4452_1_1282

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec27420_2864_1_722 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec27420_2864_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) ec27420_2864_1_129 (ec27420_2864_1_363 P) (ec27420_2864_1_703 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_723 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709551695800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) ec27420_2864_1_223) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709551695800) ec27420_2864_1_223 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec27420_2864_1_717 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_729 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790517935282666600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282666600) ec27420_2864_1_235) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790517935282666600) ec27420_2864_1_235 (ec27420_2864_1_269 P) (ec27420_2864_1_721 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_731 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13944233973689191777979191001088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) ec27420_2864_1_243) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13944233973689191777979191001088) ec27420_2864_1_243 (ec27420_2864_1_375 P) (ec27420_2864_1_718 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_733 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790517935282666600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282666600) ec27420_2864_1_247) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790517935282666600) ec27420_2864_1_247 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec27420_2864_1_729 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_736 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709551695800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) ec27420_2864_1_245) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709551695800) ec27420_2864_1_245 (ec27420_2864_1_468 P) (ec27420_2864_1_723 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_741 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13944233973689191777979191001088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) ec27420_2864_1_260) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13944233973689191777979191001088) ec27420_2864_1_260 (ec27420_2864_1_340 P) (ec27420_2864_1_731 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_745 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) ec27420_2864_1_178) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) ec27420_2864_1_178 (ec27420_2864_1_668 P) (ec27420_2864_1_722 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_746 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13944233973689191777979191001088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) ec27420_2864_1_282) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13944233973689191777979191001088) ec27420_2864_1_282 (ec27420_2864_1_37 P) (ec27420_2864_1_741 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_748 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790517935282666600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282666600) ec27420_2864_1_264) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790517935282666600) ec27420_2864_1_264 (ec27420_2864_1_475 P) (ec27420_2864_1_733 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_749 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709551695800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) ec27420_2864_1_258) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709551695800) ec27420_2864_1_258 (ec27420_2864_1_404 P) (ec27420_2864_1_736 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_751 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec27420_2864_1_204 (ec27420_2864_1_745 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_763 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790517935282666600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282666600) ec27420_2864_1_275) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790517935282666600) ec27420_2864_1_275 (ec27420_2864_1_406 P) (ec27420_2864_1_748 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_764 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709551695800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709551695800) ec27420_2864_1_281) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709551695800) ec27420_2864_1_281 (ec27420_2864_1_381 P) (ec27420_2864_1_749 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_765 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13944233973689191777979191001088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) ec27420_2864_1_297) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13944233973689191777979191001088) ec27420_2864_1_297 (ec27420_2864_1_475 P) (ec27420_2864_1_746 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_766 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709551695800) ec27420_2864_1_301 (ec27420_2864_1_764 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_771 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790517935282666600) ec27420_2864_1_296 (ec27420_2864_1_763 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_795 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13944233973689191777979191001088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13944233973689191777979191001088) ec27420_2864_1_318) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13944233973689191777979191001088) ec27420_2864_1_318 (ec27420_2864_1_406 P) (ec27420_2864_1_765 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_797 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13944233973689191777979191001088) ec27420_2864_1_332 (ec27420_2864_1_795 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1028 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → Int :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) ↦ ec27420_2864_1_26 P y

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1029 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1030 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) ↦ ec27420_2864_1_148 P y

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1031 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ ec27420_2864_1_85 P (y i)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1032 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → Int :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ ec27420_2864_1_151 P y (y i)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1033 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → @MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec27420_2864_1_1029 P i)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1034 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ ec27420_2864_1_191 (ec27420_2864_1_1029 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1035 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ ec27420_2864_1_444 P (ec27420_2864_1_1031 P y i) x

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1036 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → CommRing.{0} (ZMod (ec27420_2864_1_1034 P i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ ZMod.commRing (ec27420_2864_1_1034 P i)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1037 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ ec27420_2864_1_421 P (ec27420_2864_1_1031 P y i) x

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1038 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → Zero.{0} (ZMod (ec27420_2864_1_1034 P i)) → OfNat.{0} (ZMod (ec27420_2864_1_1034 P i)) (nat_lit 0) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ @Zero.toOfNat0.{0} (ZMod (ec27420_2864_1_1034 P i))

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1040 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → OfNat.{0} (ZMod (ec27420_2864_1_1034 P i)) (nat_lit 0) → ZMod (ec27420_2864_1_1034 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ @OfNat.ofNat.{0} (ZMod (ec27420_2864_1_1034 P i)) (nat_lit 0)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1041 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → Int :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ @HPow.hPow.{0, 0, 0} Int Nat Int (@instHPow.{0, 0} Int Nat (@instPowNat.{0} Int Int.instNatPow)) (ec27420_2864_1_16 (ec27420_2864_1_1029 P i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1042 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → Mul.{0} (@OAI.LinearAlgebra.Unitriangular.{0} (ec27420_2864_1_219 P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ @OAI.LinearAlgebra.Unitriangular.instMul.{0} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) (ec27420_2864_1_219 P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1045 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → ZMod (ec27420_2864_1_1034 P i) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ @OAI.NumberTheory.ABC.Decoder.central.{0} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.s_ne_zero P)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1046 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → AddGroupWithOne.{0} (ZMod (ec27420_2864_1_1034 P i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ @Ring.toAddGroupWithOne.{0} (ZMod (ec27420_2864_1_1034 P i)) (@CommRing.toRing.{0} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i))

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1047 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → AddGroup.{0} (ZMod (ec27420_2864_1_1034 P i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ @AddGroupWithOne.toAddGroup.{0} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1046 P i)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1049 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → Int → ZMod (ec27420_2864_1_1034 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ @Int.cast.{0} (ZMod (ec27420_2864_1_1034 P i)) (@AddGroupWithOne.toIntCast.{0} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1046 P i))

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1050 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → ZMod (ec27420_2864_1_1034 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ ec27420_2864_1_1049 P i (y i)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1051 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → ZMod (ec27420_2864_1_1034 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ ec27420_2864_1_1049 P i (ec27420_2864_1_1028 P y)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1052 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → ZMod (ec27420_2864_1_1034 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ ec27420_2864_1_1049 P i (ec27420_2864_1_1032 P y i)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1054 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → MulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ @MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) (ec27420_2864_1_219 P)))

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1055 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ ec27420_2864_1_1045 P i (ec27420_2864_1_1050 P y i)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1056 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → FunLike.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_358 P) (ec27420_2864_1_1054 P i)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ @MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_358 P) (ec27420_2864_1_1054 P i)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1057 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → ZMod (ec27420_2864_1_1034 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ ec27420_2864_1_1040 P i (ec27420_2864_1_1038 P i (@NegZeroClass.toZero.{0} (ZMod (ec27420_2864_1_1034 P i)) (@SubNegZeroMonoid.toNegZeroClass.{0} (ZMod (ec27420_2864_1_1034 P i)) (@SubtractionMonoid.toSubNegZeroMonoid.{0} (ZMod (ec27420_2864_1_1034 P i)) (@AddGroup.toSubtractionMonoid.{0} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1047 P i))))))

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1058 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_1042 P i))

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1059 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ ec27420_2864_1_1058 P i (ec27420_2864_1_1055 P y i)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1060 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → ZMod (ec27420_2864_1_1034 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ @HSub.hSub.{0, 0, 0} (ZMod (ec27420_2864_1_1034 P i)) (ZMod (ec27420_2864_1_1034 P i)) (ZMod (ec27420_2864_1_1034 P i)) (@instHSub.{0} (ZMod (ec27420_2864_1_1034 P i)) (@SubNegMonoid.toSub.{0} (ZMod (ec27420_2864_1_1034 P i)) (@AddGroup.toSubNegMonoid.{0} (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1047 P i)))) (ec27420_2864_1_1051 P y i) (ec27420_2864_1_1050 P y i)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1061 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ @DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_358 P) (ec27420_2864_1_1054 P i)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i)) (ec27420_2864_1_1056 P i) (ec27420_2864_1_1033 P i)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1062 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ ec27420_2864_1_1061 P i x

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1063 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ ec27420_2864_1_1061 P i (ec27420_2864_1_1030 P y)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1064 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ ec27420_2864_1_1061 P i (ec27420_2864_1_1031 P y i)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1065 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ ec27420_2864_1_1061 P i (ec27420_2864_1_421 P (ec27420_2864_1_1030 P y) x)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1066 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ ec27420_2864_1_1061 P i (ec27420_2864_1_1037 P y x i)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1067 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ ec27420_2864_1_1058 P i (ec27420_2864_1_1063 P y i)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1068 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ ec27420_2864_1_1058 P i (ec27420_2864_1_1064 P y i)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_1069 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec27420_2864_1_1034 P i)) (ec27420_2864_1_1036 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ ec27420_2864_1_1059 P y i (ec27420_2864_1_1062 P x i)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_0 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_9 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 380) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_13 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_14 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_3653_1_0 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_16 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.enc P C L b

omit hy in
@[reducible] noncomputable def ec27420_3653_1_17 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_4 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_1

omit hy in
@[reducible] noncomputable def ec27420_3653_1_19 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) → Fintype.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.finite P C L b

omit hy in
@[reducible] noncomputable def ec27420_3653_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec27420_3653_1_2

omit hy in
@[reducible] noncomputable def ec27420_3653_1_27 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_3653_1_17 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_18

omit hy in
@[reducible] noncomputable def ec27420_3653_1_30 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Int → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.ABC.Decoder.central.{0} Int Int.instCommRing (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.s_ne_zero P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_28

omit hy in
@[reducible] noncomputable def ec27420_3653_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_34

omit hy in
@[reducible] noncomputable def ec27420_3653_1_40 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec27420_3653_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

omit hy in
@[reducible] noncomputable def ec27420_3653_1_41 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) (nat_lit 1) ec27420_3653_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19924768308))

omit hy in
@[reducible] noncomputable def ec27420_3653_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_39

omit hy in
@[reducible] noncomputable def ec27420_3653_1_44 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) → (J : Type) → Fintype.{0} J → Fintype.{0} (Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (J : Type) (ec_h0 : Fintype.{0} J) ↦ @instFintypeProd.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) ec_h0 (ec27420_3653_1_19 P C L b)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_45 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) ec27420_3653_1_15

omit hy in
@[reducible] noncomputable def ec27420_3653_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_43

omit hy in
@[reducible] noncomputable def ec27420_3653_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_47

omit hy in
@[reducible] noncomputable def ec27420_3653_1_50 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Mul.{0} (@OAI.LinearAlgebra.Unitriangular.{0} (ec27420_3653_1_45 P) Int Int.instCommRing) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing (ec27420_3653_1_45 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_49

omit hy in
@[reducible] noncomputable def ec27420_3653_1_56 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec27420_3653_1_0 P) ec27420_3653_1_20

omit hy in
@[reducible] noncomputable def ec27420_3653_1_57 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec27420_3653_1_1 ec27420_3653_1_8 ec27420_3653_1_41

omit hy in
@[reducible] noncomputable def ec27420_3653_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_52

omit hy in
@[reducible] noncomputable def ec27420_3653_1_60 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_3653_1_56 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_64 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) → (J : Type) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (J : Type) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (j : Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.mask P C L b (@Prod.snd.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) j)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_59

omit hy in
@[reducible] noncomputable def ec27420_3653_1_68 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OfNat.ofNat.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (nat_lit 1) (@One.toOfNat1.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.LinearAlgebra.Unitriangular.instOne.{0} Int Int.instCommRing (ec27420_3653_1_45 P)))

omit hy in
@[reducible] noncomputable def ec27420_3653_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_66

omit hy in
@[reducible] noncomputable def ec27420_3653_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_70

omit hy in
@[reducible] noncomputable def ec27420_3653_1_74 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_31 (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_72

omit hy in
@[reducible] noncomputable def ec27420_3653_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_75

omit hy in
@[reducible] noncomputable def ec27420_3653_1_77 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_31 ec27420_3653_1_63 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_78 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_31 ec27420_3653_1_61 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_80 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) → (J : Type) → (J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (J : Type) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (x_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x_2 : Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) ↦ ec27420_3653_1_16 P C L b x_1 (x (@Prod.fst.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) x_2)) (@Prod.snd.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) x_2)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_82 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec27420_3653_1_77 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_83 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec27420_3653_1_78 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_76

omit hy in
@[reducible] noncomputable def ec27420_3653_1_85 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_3653_1_83 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_86 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_3653_1_82 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_84

omit hy in
@[reducible] noncomputable def ec27420_3653_1_88 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instHMul.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec27420_3653_1_50 P))

omit hy in
@[reducible] noncomputable def ec27420_3653_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_87

omit hy in
@[reducible] noncomputable def ec27420_3653_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_91

omit hy in
@[reducible] noncomputable def ec27420_3653_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_3653_1_92

omit hy in
@[reducible] noncomputable def ec27420_3653_1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec27420_3653_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec27420_3653_1_2 ec27420_3653_1_69 ec27420_3653_1_40

omit hy in
@[reducible] noncomputable def ec27420_3653_1_96 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_31 (ec27420_3653_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_99 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_31 (ec27420_3653_1_83 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_102 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_3653_1_99 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_106 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_3653_1_96 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_110 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) ↦ ec27420_3653_1_88 P (ec27420_3653_1_30 P (y (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)))

omit hy in
@[reducible] noncomputable def ec27420_3653_1_118 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec27420_3653_1_21 ec27420_3653_1_95

omit hy in
@[reducible] noncomputable def ec27420_3653_1_119 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec27420_3653_1_18 ec27420_3653_1_58 ec27420_3653_1_57

omit hy in
@[reducible] noncomputable def ec27420_3653_1_126 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HMul.hMul.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@instHMul.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (ec27420_3653_1_50 P)) (ec27420_3653_1_68 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec27420_3653_1_28 ec27420_3653_1_11 ec27420_3653_1_119

omit hy in
@[reducible] noncomputable def ec27420_3653_1_150 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → (J : Type) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (J : Type) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (j : Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) ↦ ec27420_3653_1_88 P (ec27420_3653_1_30 P (y i)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.mask P C L b (@Prod.snd.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) j))

omit hy in
@[reducible] noncomputable def ec27420_3653_1_160 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec27420_3653_1_34 ec27420_3653_1_12 ec27420_3653_1_141

omit hy in
@[reducible] noncomputable def ec27420_3653_1_163 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → (J : Type) → (J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (J : Type) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (jb : Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) ↦ ec27420_3653_1_16 P C L b i (ec27420_3653_1_110 P y (x (@Prod.fst.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) jb))) (@Prod.snd.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) jb)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_164 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) → (J : Type) → (J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (J : Type) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (x_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x_2 : Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) ↦ ec27420_3653_1_16 P C L b x_1 (ec27420_3653_1_126 P (x (@Prod.fst.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) x_2))) (@Prod.snd.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) x_2)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_176 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_39) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec27420_3653_1_39 (ec27420_3653_1_56 P) ec27420_3653_1_160

omit hy in
@[reducible] noncomputable def ec27420_3653_1_182 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec27420_3653_1_43 ec27420_3653_1_10 (ec27420_3653_1_176 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_186 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → (J : Type) → (J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (J : Type) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (x_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x_2 : Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) ↦ ec27420_3653_1_16 P C L b x_1 (ec27420_3653_1_126 P (ec27420_3653_1_110 P y (x (@Prod.fst.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) x_2)))) (@Prod.snd.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) x_2)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_197 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec27420_3653_1_47 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec27420_3653_1_182 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_202 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_49) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec27420_3653_1_49 (ec27420_3653_1_60 P) (ec27420_3653_1_197 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_206 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_52) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec27420_3653_1_52 (ec27420_3653_1_14 P) (ec27420_3653_1_202 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_212 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec27420_3653_1_59 (ec27420_3653_1_106 P) (ec27420_3653_1_206 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_216 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_66) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec27420_3653_1_66 (ec27420_3653_1_86 P) (ec27420_3653_1_212 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_217 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec27420_3653_1_70 (ec27420_3653_1_13 P) (ec27420_3653_1_216 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_219 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_72) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec27420_3653_1_72 (ec27420_3653_1_102 P) (ec27420_3653_1_217 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_222 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_75) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec27420_3653_1_75 (ec27420_3653_1_85 P) (ec27420_3653_1_219 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_223 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_76) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec27420_3653_1_76 (ec27420_3653_1_77 P) (ec27420_3653_1_222 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_225 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_84) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec27420_3653_1_84 (ec27420_3653_1_78 P) (ec27420_3653_1_223 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_227 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_87) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec27420_3653_1_87 ec27420_3653_1_71 (ec27420_3653_1_225 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_228 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19924768308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19924768308) ec27420_3653_1_91) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19924768308) ec27420_3653_1_91 (ec27420_3653_1_27 P) (ec27420_3653_1_227 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_230 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19924768308) ec27420_3653_1_92 (ec27420_3653_1_228 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_408 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec27420_3653_1_16 P C L b i

omit hy in
@[reducible] noncomputable def ec27420_3653_1_409 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec27420_3653_1_408 P C L b i

omit hy in
@[reducible] noncomputable def ec27420_3653_1_410 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) → (J : Type) → (J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (J : Type) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (jb : Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) ↦ x (@Prod.fst.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) jb)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_411 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) → (J : Type) → (J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (J : Type) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (jb : Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) ↦ ec27420_3653_1_126 P (ec27420_3653_1_410 P C L b J x jb)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_412 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec27420_3653_1_16 P C L b i

omit hy in
@[reducible] noncomputable def ec27420_3653_1_413 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec27420_3653_1_412 P C L b i

omit hy in
@[reducible] noncomputable def ec27420_3653_1_414 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → (J : Type) → (J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (J : Type) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (jb : Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) ↦ ec27420_3653_1_110 P y (x (@Prod.fst.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) jb))

omit hy in
@[reducible] noncomputable def ec27420_3653_1_415 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) → (L : Real) → (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) → (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) → (J : Type) → (J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (b : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad P C L) (y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Int) (J : Type) (x : J → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (jb : Prod.{0, 0} J (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.I P C L b)) ↦ ec27420_3653_1_126 P (ec27420_3653_1_414 P C L b y J x jb)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


