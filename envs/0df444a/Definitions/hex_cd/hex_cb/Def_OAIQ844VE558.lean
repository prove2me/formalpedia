-- Prove2me | Definitions.hex_cd.hex_cb.Def_OAIQ844VE558
-- name    : OAIQ844VE558
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T06:30:45.528242+00:00
-- url     : https://prove2.me/theorems/cdcb69a0-5879-5650-9cf3-5308891ce245
-- title:
--   Definitions bundle OAIQ844VE558 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 628 declarations of OpenAI's Lean: 274 definitions and 354 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_182`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_238`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_316`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_380`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_389`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_406`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_407`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_425`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_427`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_433`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_442`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_452`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_453`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_454`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_460`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_464`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_467`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_472`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_475`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_476`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_477`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_485`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_486`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_488`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_489`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_491`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_497`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_498`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_505`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_506`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_510`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_511`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_512`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_526`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_527`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_528`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_529`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_530`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_533` and 234 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_TransportSchedule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportSchedule.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE539`, `OAIQ844VE541`, `OAIQ844VE543`, `OAIQ844VE544`, `OAIQ844VE545`, `OAIQ844VE546`, `OAIQ844VE547`, `OAIQ844VE548`, `OAIQ844VE549`, `OAIQ844VE550`, `OAIQ844VE551` and `OAIQ844VE552` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE566`.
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
import Definitions.hex_b2.hex_da.Def_OAIQ844VE539
import Definitions.hex_e2.hex_60.Def_OAIQ844VE541
import Definitions.hex_b5.hex_1f.Def_OAIQ844VE543
import Definitions.hex_0f.hex_0c.Def_OAIQ844VE544
import Definitions.hex_4e.hex_9a.Def_OAIQ844VE545
import Definitions.hex_de.hex_27.Def_OAIQ844VE546
import Definitions.hex_a2.hex_4c.Def_OAIQ844VE547
import Definitions.hex_c2.hex_c7.Def_OAIQ844VE548
import Definitions.hex_9a.hex_b5.Def_OAIQ844VE549
import Definitions.hex_53.hex_0e.Def_OAIQ844VE550
import Definitions.hex_a6.hex_4d.Def_OAIQ844VE551
import Definitions.hex_4b.hex_45.Def_OAIQ844VE552

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec85815_5526_1_1504 :
    Nat :=
  ec85815_5526_1_41 ec85815_5526_1_1491

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1745 :
    Nat :=
  Nat.add ec85815_5526_1_1466 ec85815_5526_1_1504

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1878 :
    Nat :=
  Nat.add ec85815_5526_1_1745 ec85815_5526_1_1770

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1957 :
    Nat :=
  Nat.add ec85815_5526_1_1819 ec85815_5526_1_1878

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2100 :
    Nat :=
  Nat.add ec85815_5526_1_1957 ec85815_5526_1_2018

omit hf hc in
theorem ec85815_5526_1_2788 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_103 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 ec85815_5526_1_319) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2031 P C i ec85815_5526_1_319 (ec85815_5526_1_103 P) (ec85815_5526_1_1355 P) (ec85815_5526_1_2766 P C i)

omit hf hc in
theorem ec85815_5526_1_2789 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (ec85815_5526_1_103 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 ec85815_5526_1_319) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i ec85815_5526_1_319 (ec85815_5526_1_103 P) (ec85815_5526_1_1355 P) (ec85815_5526_1_2766 P C i)

omit hf hc in
theorem ec85815_5526_1_2808 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real ec85815_5526_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec85815_5526_1_66) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1461 ec85815_5526_1_1490) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2517 P C f (ec85815_5526_1_2330 P C f)

omit hf hc in
theorem ec85815_5526_1_2809 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1461 ec85815_5526_1_1490) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2808 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 125) (nat_lit 3) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

omit hf hc in
theorem ec85815_5526_1_2810 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_5526_1_103 P))) (Nat.mul (nat_lit 300) ec85815_5526_1_1109) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2033 P C i (ec85815_5526_1_103 P) ec85815_5526_1_1109 (nat_lit 300) (ec85815_5526_1_2788 P C i)

omit hf hc in
theorem ec85815_5526_1_2834 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (ec85815_5526_1_529 P) ec85815_5526_1_1087 → @Eq.{1} Real (ec85815_5526_1_529 P) (ec85815_5526_1_166 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1121 ec85815_5526_1_1087) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2040 P C i (ec85815_5526_1_166 P) (ec85815_5526_1_529 P) ec85815_5526_1_1121 ec85815_5526_1_1087 (ec85815_5526_1_2810 P C i)

omit hf hc in
theorem ec85815_5526_1_2842 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 2559)) ec85815_5526_1_1741) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1741 Bool.false (nat_lit 2559) (ec85815_5526_1_2809 P C f)

omit hf hc in
theorem ec85815_5526_1_2981 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE (ec85815_5526_1_152 P) (ec85815_5526_1_103 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1308 ec85815_5526_1_1116) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2235 P C i (ec85815_5526_1_2789 P C i)

omit hf hc in
theorem ec85815_5526_1_2990 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1308 ec85815_5526_1_1116) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2981 P C i (ec85815_5526_1_2024 P)

omit hf hc in
theorem ec85815_5526_1_3001 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.mul (Nat.succ (nat_lit 1140326399)) ec85815_5526_1_1565) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2035 P C i ec85815_5526_1_1565 Bool.false (nat_lit 1140326399) (ec85815_5526_1_2990 P C i)

omit hf hc in
theorem ec85815_5526_1_3090 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1352 ec85815_5526_1_1767) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2786 P (ec85815_5526_1_2663 P)

omit hf hc in
theorem ec85815_5526_1_3097 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) ec85815_5526_1_1865 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1824 ec85815_5526_1_1865) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1933 P ec85815_5526_1_1824 ec85815_5526_1_1865 Bool.false Bool.true (ec85815_5526_1_3090 P)

omit hf hc in
theorem ec85815_5526_1_3214 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) ec85815_5526_1_1504 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1466 ec85815_5526_1_1504) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2051 P C m ν ec85815_5526_1_1466 ec85815_5526_1_1504 Bool.false Bool.true (ec85815_5526_1_3207 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_5526_1_707 P) (ec85815_5526_1_108 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1334 ec85815_5526_1_1273) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3019 P C f (ec85815_5526_1_3101 P C f)

omit hf hc in
theorem ec85815_5526_1_3313 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1334 ec85815_5526_1_1273) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3312 P C f (ec85815_5526_1_1302 P)

omit hf hc in
theorem ec85815_5526_1_3316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 25599)) ec85815_5526_1_1629) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1629 Bool.false (nat_lit 25599) (ec85815_5526_1_3313 P C f)

omit hf hc in
theorem ec85815_5526_1_3348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1656 ec85815_5526_1_1744) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3276 P C f (ec85815_5526_1_2842 P C f)

omit hf hc in
theorem ec85815_5526_1_3361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1824 ec85815_5526_1_1865) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_3097 P (ec85815_5526_1_3237 P)

omit hf hc in
theorem ec85815_5526_1_3401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1738 ec85815_5526_1_1850) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2995 P C f (ec85815_5526_1_3348 P C f)

omit hf hc in
theorem ec85815_5526_1_3416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) ec85815_5526_1_1878 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1819 ec85815_5526_1_1878) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2051 P C m ν ec85815_5526_1_1819 ec85815_5526_1_1878 Bool.true Bool.true (ec85815_5526_1_3414 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1604 ec85815_5526_1_1636) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3344 P C f (ec85815_5526_1_3316 P C f)

omit hf hc in
theorem ec85815_5526_1_3419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1832 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1813 ec85815_5526_1_1832) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1813 ec85815_5526_1_1832 Bool.false Bool.false (ec85815_5526_1_3418 P C f)

omit hf hc in
theorem ec85815_5526_1_3426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1897 ec85815_5526_1_1953) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_3353 P (ec85815_5526_1_3361 P)

omit hf hc in
theorem ec85815_5526_1_3437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1882 ec85815_5526_1_1910) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3397 P C f (ec85815_5526_1_3401 P C f)

omit hf hc in
theorem ec85815_5526_1_3440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1813 ec85815_5526_1_1832) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3419 P C f (ec85815_5526_1_3407 P C f)

omit hf hc in
theorem ec85815_5526_1_3445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (@LE.le.{0} Real Real.instLE (ec85815_5526_1_603 P) (ec85815_5526_1_760 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (@LE.le.{0} Real Real.instLE (ec85815_5526_1_603 P) (ec85815_5526_1_760 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) (Nat.add ec85815_5526_1_2010 ec85815_5526_1_2069) (ec85815_5526_1_1933 P ec85815_5526_1_2010 ec85815_5526_1_2069 Bool.true Bool.true (ec85815_5526_1_1933 P ec85815_5526_1_1873 ec85815_5526_1_1893 Bool.true Bool.false (ec85815_5526_1_3089 P (ec85815_5526_1_2817 P (ec85815_5526_1_2705 P (ec85815_5526_1_2632 P (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec85815_5526_1_603 P) (ec85815_5526_1_760 P) h))))) (ec85815_5526_1_3306 P)) (ec85815_5526_1_3426 P)) (@Eq.refl.{1} Bool Bool.true)

omit hf hc in
theorem ec85815_5526_1_3446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec85815_5526_1_603 P) (ec85815_5526_1_760 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec85815_5526_1_603 P) (ec85815_5526_1_760 P)) (ec85815_5526_1_3445 P)

omit hf hc in
theorem ec85815_5526_1_3447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp (ec85815_5526_1_522 P)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.price m ν t) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C))) (ec85815_5526_1_522 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.price_bound P C f m ν hf hc t (ec85815_5526_1_522 P) (ec85815_5526_1_3446 P)

omit hf hc in
theorem ec85815_5526_1_3448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 360) (@instOfNatAtLeastTwo.{0} Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 358) (instOfNatNat (nat_lit 358))))))))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.price m ν t) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C))) (ec85815_5526_1_522 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (ht : @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 360) (@instOfNatAtLeastTwo.{0} Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 358) (instOfNatNat (nat_lit 358)))))))))) ↦ ec85815_5526_1_3447 P C f m ν hf hc t ht

omit hf hc in
theorem ec85815_5526_1_3449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 360) (@instOfNatAtLeastTwo.{0} Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 358) (instOfNatNat (nat_lit 358))))))))) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec85815_5526_1_1095 P C f (ec85815_5526_1_522 P)) (ec85815_5526_1_687 P C) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec85815_5526_1_77 m ν t) (ec85815_5526_1_687 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (ht : @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 360) (@instOfNatAtLeastTwo.{0} Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 358) (instOfNatNat (nat_lit 358)))))))))) ↦ @ec85815_5526_1_2 (ec85815_5526_1_77 m ν t) (ec85815_5526_1_1095 P C f (ec85815_5526_1_522 P)) (ec85815_5526_1_687 P C) (ec85815_5526_1_3448 P C f m ν hf hc t ht)

omit hf hc in
theorem ec85815_5526_1_3450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1949 ec85815_5526_1_2020) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3435 P C f (ec85815_5526_1_3437 P C f)

omit hf hc in
theorem ec85815_5526_1_3454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1888 ec85815_5526_1_1921) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5526_1_3443 P C f hf (ec85815_5526_1_3440 P C f)

omit hf hc in
theorem ec85815_5526_1_3455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_2098 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_2062 ec85815_5526_1_2098) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_2062 ec85815_5526_1_2098 Bool.true Bool.false (ec85815_5526_1_3454 P C f hf)

omit hf hc in
theorem ec85815_5526_1_3471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_2062 ec85815_5526_1_2098) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5526_1_3455 P C f hf (ec85815_5526_1_3450 P C f)

omit hf hc in
theorem ec85815_5526_1_3472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_2111 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_2107 ec85815_5526_1_2111) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5526_1_2142 P C f (ec85815_5526_1_3471 P C f hf)

omit hf hc in
theorem ec85815_5526_1_3474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → Not (@LE.le.{0} Real Real.instLE (ec85815_5526_1_467 m ν) (ec85815_5526_1_914 P C)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (h : Not (@LE.le.{0} Real Real.instLE (ec85815_5526_1_467 m ν) (ec85815_5526_1_914 P C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν) (Nat.add ec85815_5526_1_2100 ec85815_5526_1_2105) (ec85815_5526_1_3473 P C m ν ec85815_5526_1_2100 ec85815_5526_1_2105 Bool.true Bool.true (ec85815_5526_1_3473 P C m ν ec85815_5526_1_1957 ec85815_5526_1_2018 Bool.true Bool.false (ec85815_5526_1_3416 P C m ν (ec85815_5526_1_3473 P C m ν ec85815_5526_1_1745 ec85815_5526_1_1770 Bool.true Bool.false (ec85815_5526_1_3214 P C m ν (ec85815_5526_1_2055 P C m ν ec85815_5526_1_1491 Bool.true (nat_lit 32767) (ec85815_5526_1_3170 P C m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec85815_5526_1_467 m ν) (ec85815_5526_1_914 P C) h)))) (ec85815_5526_1_3352 P C m ν))) (ec85815_5526_1_3438 P C m ν)) (ec85815_5526_1_3451 P C f m ν hf hc)) (@Eq.refl.{1} Bool Bool.true)

omit hf hc in
theorem ec85815_5526_1_3475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → @LE.le.{0} Real Real.instLE (ec85815_5526_1_467 m ν) (ec85815_5526_1_914 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec85815_5526_1_467 m ν) (ec85815_5526_1_914 P C)) (ec85815_5526_1_3474 P C f m ν hf hc)

omit hf hc in
theorem ec85815_5526_1_3476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec85815_5526_1_528 P C i) (ec85815_5526_1_687 P C) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec85815_5526_1_467 m ν) (ec85815_5526_1_528 P C i)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec85815_5526_1_687 P C) (ec85815_5526_1_687 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ (fun x_perm0 => @add_le_add.{0} Real Real.instAdd Real.instPreorder ec85815_5526_1_92 ec85815_5526_1_87 (ec85815_5526_1_467 m ν) (ec85815_5526_1_687 P C) (ec85815_5526_1_528 P C i) (ec85815_5526_1_687 P C) (ec85815_5526_1_3475 P C f m ν hf hc) x_perm0)

omit hf hc in
theorem ec85815_5526_1_3485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec85815_5526_1_1342 P C f) (ec85815_5526_1_914 P C)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec85815_5526_1_1342 P C f) (ec85815_5526_1_914 P C))) ↦ ec85815_5526_1_2139 P C f (ec85815_5526_1_3472 P C f hf (ec85815_5526_1_3453 P C f (ec85815_5526_1_3480 P C f ec85815_5526_1_2004 ec85815_5526_1_2070 Bool.true Bool.true (ec85815_5526_1_3432 P C f (ec85815_5526_1_3480 P C f ec85815_5526_1_1625 ec85815_5526_1_1755 Bool.true Bool.false (ec85815_5526_1_3481 P C f ec85815_5526_1_1617 Bool.true (nat_lit 2559) (ec85815_5526_1_3320 P C f (ec85815_5526_1_943 P C (ec85815_5526_1_3482 P C f) (ec85815_5526_1_3483 P C f h) (ec85815_5526_1_1712 P C)))) (ec85815_5526_1_3400 P C f))) (ec85815_5526_1_3412 P C f hf (ec85815_5526_1_3371 P C f (ec85815_5526_1_3480 P C f ec85815_5526_1_1771 ec85815_5526_1_1779 Bool.false Bool.false (ec85815_5526_1_3481 P C f ec85815_5526_1_1768 Bool.false (nat_lit 2559) (ec85815_5526_1_3382 P C f ((ec85815_5526_1_3478 P C f).2.2.2.2.1 (ec85815_5526_1_3484 P C f h)))) (ec85815_5526_1_3481 P C f ec85815_5526_1_1774 Bool.false (nat_lit 2559) (ec85815_5526_1_3375 P C f ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_5526_1_829 f) (ec85815_5526_1_145 P C)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec85815_5526_1_3479 P C f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec85815_5526_1_3479 P C f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec85815_5526_1_3482 P C f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec85815_5526_1_3479 P C f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5526_1_760 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec85815_5526_1_3482 P C f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec85815_5526_1_3478 P C f).1 (ec85815_5526_1_1592 P)) (ec85815_5526_1_3484 P C f h)))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit hf hc in
theorem ec85815_5526_1_3486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec85815_5526_1_1342 P C f) (ec85815_5526_1_914 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ @Classical.byContradiction (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec85815_5526_1_1342 P C f) (ec85815_5526_1_914 P C)) (ec85815_5526_1_3485 P C f hf)

omit hf hc in
theorem ec85815_5526_1_3487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 360) (@instOfNatAtLeastTwo.{0} Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 358) (instOfNatNat (nat_lit 358))))))))) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec85815_5526_1_77 m ν t) (ec85815_5526_1_687 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (ht : @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 360) (@instOfNatAtLeastTwo.{0} Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 358) (instOfNatNat (nat_lit 358)))))))))) ↦ ec85815_5526_1_3449 P C f m ν hf hc t ht (ec85815_5526_1_3486 P C f hf)

omit hf hc in
theorem ec85815_5526_1_3488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (t : Int), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 360) (@instOfNatAtLeastTwo.{0} Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 358) (instOfNatNat (nat_lit 358))))))))) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec85815_5526_1_830 P C m ν i) (ec85815_5526_1_1169 P C) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec85815_5526_1_77 m ν t) (ec85815_5526_1_830 P C m ν i)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec85815_5526_1_687 P C) (ec85815_5526_1_1169 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (t : Int) (ht : @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 360) (@instOfNatAtLeastTwo.{0} Real (nat_lit 360) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 359) (instOfNatNat (nat_lit 359))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 358) (instOfNatNat (nat_lit 358)))))))))) ↦ (fun x_perm0 => @add_le_add.{0} Real Real.instAdd Real.instPreorder ec85815_5526_1_92 ec85815_5526_1_87 (ec85815_5526_1_77 m ν t) (ec85815_5526_1_687 P C) (ec85815_5526_1_830 P C m ν i) (ec85815_5526_1_1169 P C) (ec85815_5526_1_3487 P C f m ν hf hc t ht) x_perm0)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportSchedule
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds along the geometric sequence of box scales

At scale `u` the allowance `costBound` is `(u/H)^(1/10000)`. On the interval
from `span P 387` to `20 * H / K` it is small enough for Hermite
interpolation and large enough for congruence correction. Its increase
in a single expansion step covers the square of its current value.
This bounds the sum of all previous transport costs.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion Real

variable (P : ProbeParameters)

namespace Range

variable {P} {u : ℝ} (h : Range P u)
include h

omit h in
theorem ec91734_1896_1_133 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec91734_1896_1_47) u :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ @And.left (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec91734_1896_1_47) u) (@LE.le.{0} Real Real.instLE u (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (ec91734_1896_1_29 (@OfNat.ofNat.{0} Real (nat_lit 20) (@instOfNatAtLeastTwo.{0} Real (nat_lit 20) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 19) (instOfNatNat (nat_lit 19))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 18) (instOfNatNat (nat_lit 18))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P))) h

omit h in
theorem ec91734_1896_1_274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2451670820708948) ec91734_1896_1_83 (ec91734_1896_1_223 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_1896_1_19 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1896_1_83 ec91734_1896_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_227 P u ec91734_1896_1_43 (ec91734_1896_1_19 P) (ec91734_1896_1_191 P) (ec91734_1896_1_267 P u)

omit h in
theorem ec91734_1896_1_276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1896_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec91734_1896_1_19 P))) (Nat.mul (nat_lit 300) ec91734_1896_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_229 P u (ec91734_1896_1_19 P) ec91734_1896_1_118 (nat_lit 300) (ec91734_1896_1_274 P u)

omit h in
theorem ec91734_1896_1_279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2451670820708948) ec91734_1896_1_83 (ec91734_1896_1_223 P u)) (ec91734_1896_1_53 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1896_1_83 ec91734_1896_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_225 P u ec91734_1896_1_42 (ec91734_1896_1_53 P) (ec91734_1896_1_166 P) (ec91734_1896_1_272 P u)

omit h in
theorem ec91734_1896_1_281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1896_1_228 P u) (ec91734_1896_1_53 P) ec91734_1896_1_116 → @Eq.{1} Real (ec91734_1896_1_53 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec91734_1896_1_19 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add ec91734_1896_1_121 ec91734_1896_1_116) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_234 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec91734_1896_1_19 P)) (ec91734_1896_1_53 P) ec91734_1896_1_121 ec91734_1896_1_116 (ec91734_1896_1_276 P u)

omit h in
theorem ec91734_1896_1_313 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2451670820708948) ec91734_1896_1_83 (ec91734_1896_1_223 P u)) ec91734_1896_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1896_1_83 ec91734_1896_1_28) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_225 P u ec91734_1896_1_28 ec91734_1896_1_50 ec91734_1896_1_71 (ec91734_1896_1_300 P u)

omit h in
theorem ec91734_1896_1_318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1896_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_1896_1_50) (Nat.mul (nat_lit 100) ec91734_1896_1_102) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_235 P u ec91734_1896_1_50 ec91734_1896_1_102 (nat_lit 100) (ec91734_1896_1_313 P u)

omit h in
theorem ec91734_1896_1_324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2451670820708948) ec91734_1896_1_83 (ec91734_1896_1_223 P u)) ec91734_1896_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1896_1_83 ec91734_1896_1_8) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_225 P u ec91734_1896_1_8 ec91734_1896_1_13 ec91734_1896_1_36 (ec91734_1896_1_317 P u)

omit h in
theorem ec91734_1896_1_328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2451670820708948) ec91734_1896_1_83 (ec91734_1896_1_223 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_1896_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1896_1_83 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_227 P u (nat_lit 1) ec91734_1896_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2451670820708948)) (ec91734_1896_1_323 P u)

omit h in
theorem ec91734_1896_1_332 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1896_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_1896_1_24)) (Nat.mul (nat_lit 69) ec91734_1896_1_87) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_229 P u ec91734_1896_1_24 ec91734_1896_1_87 (nat_lit 69) (ec91734_1896_1_328 P u)

omit h in
theorem ec91734_1896_1_337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1896_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_1896_1_50) ec91734_1896_1_107 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_1896_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_1896_1_50) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add ec91734_1896_1_90 ec91734_1896_1_107) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_233 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_1896_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_1896_1_50) ec91734_1896_1_90 ec91734_1896_1_107 (ec91734_1896_1_332 P u)

omit h in
theorem ec91734_1896_1_357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_1896_1_53 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec91734_1896_1_19 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add ec91734_1896_1_121 ec91734_1896_1_116) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_281 P u (ec91734_1896_1_279 P u)

omit h in
theorem ec91734_1896_1_358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add ec91734_1896_1_121 ec91734_1896_1_116) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_357 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec91734_1896_1_0 P) ec91734_1896_1_20 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit h in
theorem ec91734_1896_1_359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.mul (Nat.succ (nat_lit 40319844351)) ec91734_1896_1_161) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_230 P u ec91734_1896_1_161 Bool.false (nat_lit 40319844351) (ec91734_1896_1_358 P u)

omit h in
theorem ec91734_1896_1_381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_1896_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_1896_1_50) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add ec91734_1896_1_90 ec91734_1896_1_107) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_337 P u (ec91734_1896_1_318 P u)

omit h in
theorem ec91734_1896_1_382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add ec91734_1896_1_90 ec91734_1896_1_107) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_381 P u OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit h in
theorem ec91734_1896_1_384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.mul (Nat.succ (nat_lit 2409740697548)) ec91734_1896_1_150) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_230 P u ec91734_1896_1_150 Bool.true (nat_lit 2409740697548) (ec91734_1896_1_382 P u)

omit h in
theorem ec91734_1896_1_385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) ec91734_1896_1_199 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add ec91734_1896_1_153 ec91734_1896_1_199) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_232 P u ec91734_1896_1_153 ec91734_1896_1_199 Bool.true Bool.false (ec91734_1896_1_384 P u)

omit h in
theorem ec91734_2190_1_186 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec91734_2190_1_84) u :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ @And.left (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec91734_2190_1_84) u) (@LE.le.{0} Real Real.instLE u (ec91734_2190_1_70 (ec91734_2190_1_54 ec91734_2190_1_85 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P))) h

omit h in
theorem ec91734_2190_1_559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_183 ec91734_2190_1_208) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2190_1_558 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91734_2190_1_133 P) u (ec91734_2190_1_186 P u h) (ec91734_2190_1_244 P))

omit h in
theorem ec91734_2190_1_562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 4)) ec91734_2190_1_261) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2190_1_364 P u ec91734_2190_1_261 Bool.false (nat_lit 4) (ec91734_2190_1_559 P u h)

omit h in
theorem ec91734_2190_1_565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_293 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_265 ec91734_2190_1_293) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2190_1_359 P u ec91734_2190_1_265 ec91734_2190_1_293 Bool.false Bool.false (ec91734_2190_1_562 P u h)

omit h in
theorem ec91734_2190_1_585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_279 ec91734_2190_1_205) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2190_1_584 P u ((ec91734_2190_1_59 P u).2.2.2.2.2.2.2.2.2.2.1 ((ec91734_2190_1_59 P u).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2190_1_133 P) u (ec91734_2190_1_244 P) (ec91734_2190_1_186 P u h)) ((ec91734_2190_1_27 P).2.1 (ec91734_2190_1_180 P))))

omit h in
theorem ec91734_2190_1_586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 4)) ec91734_2190_1_302) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2190_1_364 P u ec91734_2190_1_302 Bool.false (nat_lit 4) (ec91734_2190_1_585 P u h)

omit h in
theorem ec91734_2190_1_587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_283 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_303 ec91734_2190_1_283) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2190_1_359 P u ec91734_2190_1_303 ec91734_2190_1_283 Bool.false Bool.true (ec91734_2190_1_586 P u h)

omit h in
theorem ec91734_2190_1_615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_265 ec91734_2190_1_293) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2190_1_565 P u h (ec91734_2190_1_604 P u)

omit h in
theorem ec91734_2190_1_616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_327 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_318 ec91734_2190_1_327) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2190_1_359 P u ec91734_2190_1_318 ec91734_2190_1_327 Bool.false Bool.true (ec91734_2190_1_615 P u h)

omit h in
theorem ec91734_2190_1_620 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_303 ec91734_2190_1_283) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2190_1_587 P u h (ec91734_2190_1_611 P u)

omit h in
theorem ec91734_2190_1_621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_331 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_323 ec91734_2190_1_331) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2190_1_359 P u ec91734_2190_1_323 ec91734_2190_1_331 Bool.true Bool.false (ec91734_2190_1_620 P u h)

omit h in
theorem ec91734_2190_1_625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_318 ec91734_2190_1_327) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2190_1_616 P u h (ec91734_2190_1_612 P u)

omit h in
theorem ec91734_2190_1_627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_323 ec91734_2190_1_331) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2190_1_621 P u h (ec91734_2190_1_624 P u)

omit h in
theorem ec91734_2190_1_628 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_348 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_345 ec91734_2190_1_348) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2190_1_359 P u ec91734_2190_1_345 ec91734_2190_1_348 Bool.true Bool.false (ec91734_2190_1_627 P u h)

omit h in
theorem ec91734_2190_1_629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_345 ec91734_2190_1_348) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2190_1_628 P u h (ec91734_2190_1_626 P u)

omit h in
theorem ec91734_2190_1_630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_373 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_372 ec91734_2190_1_373) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2190_1_359 P u ec91734_2190_1_372 ec91734_2190_1_373 Bool.true Bool.true (ec91734_2190_1_629 P u h)

omit h in
theorem ec91734_2190_1_633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → Not (@LE.le.{0} Real Real.instLE (ec91734_2190_1_120 P) (ec91734_2190_1_137 P u)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec91734_2190_1_120 P) (ec91734_2190_1_137 P u))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) (Nat.add ec91734_2190_1_372 ec91734_2190_1_373) (ec91734_2190_1_630 P u h (ec91734_2190_1_623 P u (ec91734_2190_1_631 P u ec91734_2190_1_324 ec91734_2190_1_340 Bool.true Bool.true (ec91734_2190_1_631 P u ec91734_2190_1_259 ec91734_2190_1_312 Bool.true Bool.false (ec91734_2190_1_364 P u ec91734_2190_1_257 Bool.true (nat_lit 49999) (ec91734_2190_1_568 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec91734_2190_1_632 P u) (ec91734_2190_1_120 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec91734_2190_1_120 P) (ec91734_2190_1_632 P u) h_1) (ec91734_2190_1_138 P u).1))) (ec91734_2190_1_607 P u)) (ec91734_2190_1_625 P u h)))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma le_costBound : exp (-P.X / 20) ≤ costBound P u := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec91734_2190_1_120 P) (ec91734_2190_1_137 P u)) (ec91734_2190_1_633 P u h))

omit h in
theorem ec91734_2311_1_40 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real Real.instLE (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 20) (@instOfNatAtLeastTwo.{0} Real (nat_lit 20) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 19) (instOfNatNat (nat_lit 19))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 18) (instOfNatNat (nat_lit 18))))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.costBound P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.le_costBound P u h

omit h in
@[reducible] noncomputable def ec91734_2311_1_97 :
    Nat :=
  ec91734_2311_1_74 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_2311_1_154 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_2311_1_97

omit h in
@[reducible] noncomputable def ec91734_2311_1_182 :
    Nat :=
  ec91734_2311_1_74 ec91734_2311_1_6

omit h in
@[reducible] noncomputable def ec91734_2311_1_238 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec91734_2311_1_154

omit h in
theorem ec91734_2311_1_282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2311_1_2 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2311_1_2 P) ec91734_2311_1_72)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2311_1_2 P) ec91734_2311_1_72)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec91734_2311_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2311_1_2 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2311_1_2 P) → @LE.le.{0} Real Real.instLE (ec91734_2311_1_2 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2311_1_2 P) ec91734_2311_1_72) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91734_2311_1_62 P ec91734_2311_1_72 (@Eq.refl.{1} Bool Bool.true)).2

omit h in
theorem ec91734_2311_1_284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2311_1_2 P) ec91734_2311_1_55)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec91734_2311_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2311_1_2 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91734_2311_1_62 P ec91734_2311_1_55 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit h in
@[reducible] noncomputable def ec91734_2311_1_316 :
    Nat :=
  Nat.add ec91734_2311_1_149 ec91734_2311_1_182

omit h in
@[reducible] noncomputable def ec91734_2311_1_380 :
    Nat :=
  ec91734_2311_1_364 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_2311_1_389 :
    Nat :=
  ec91734_2311_1_364 ec91734_2311_1_5

omit h in
@[reducible] noncomputable def ec91734_2311_1_406 :
    Nat :=
  ec91734_2311_1_364 ec91734_2311_1_46

omit h in
@[reducible] noncomputable def ec91734_2311_1_407 :
    Nat :=
  ec91734_2311_1_361 ec91734_2311_1_46

omit h in
@[reducible] noncomputable def ec91734_2311_1_425 :
    Nat :=
  Nat.mul (nat_lit 69) ec91734_2311_1_407

omit h in
@[reducible] noncomputable def ec91734_2311_1_427 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_2311_1_406

omit h in
@[reducible] noncomputable def ec91734_2311_1_433 :
    Nat :=
  ec91734_2311_1_361 ec91734_2311_1_165

omit h in
@[reducible] noncomputable def ec91734_2311_1_442 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 433250)) ec91734_2311_1_427

omit h in
@[reducible] noncomputable def ec91734_2311_1_452 :
    Nat :=
  Nat.mul (nat_lit 230) ec91734_2311_1_436

omit h in
@[reducible] noncomputable def ec91734_2311_1_453 :
    Nat :=
  ec91734_2311_1_361 ec91734_2311_1_214

omit h in
@[reducible] noncomputable def ec91734_2311_1_454 :
    Nat :=
  Nat.mul (nat_lit 280) ec91734_2311_1_433

omit h in
@[reducible] noncomputable def ec91734_2311_1_460 :
    Nat :=
  ec91734_2311_1_361 ec91734_2311_1_277

omit h in
@[reducible] noncomputable def ec91734_2311_1_464 :
    Nat :=
  Nat.mul (nat_lit 100) ec91734_2311_1_450

omit h in
@[reducible] noncomputable def ec91734_2311_1_467 :
    Nat :=
  Nat.mul (nat_lit 594) ec91734_2311_1_453

omit h in
@[reducible] noncomputable def ec91734_2311_1_472 :
    Nat :=
  ec91734_2311_1_361 ec91734_2311_1_289

omit h in
@[reducible] noncomputable def ec91734_2311_1_475 :
    Nat :=
  ec91734_2311_1_471 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_2311_1_476 :
    Nat :=
  ec91734_2311_1_470 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_2311_1_477 :
    Nat :=
  ec91734_2311_1_364 ec91734_2311_1_289

omit h in
@[reducible] noncomputable def ec91734_2311_1_485 :
    Nat :=
  ec91734_2311_1_364 ec91734_2311_1_306

omit h in
@[reducible] noncomputable def ec91734_2311_1_486 :
    Nat :=
  ec91734_2311_1_361 ec91734_2311_1_306

omit h in
@[reducible] noncomputable def ec91734_2311_1_488 :
    Nat :=
  ec91734_2311_1_471 ec91734_2311_1_12

omit h in
@[reducible] noncomputable def ec91734_2311_1_489 :
    Nat :=
  ec91734_2311_1_470 ec91734_2311_1_12

omit h in
@[reducible] noncomputable def ec91734_2311_1_491 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_2311_1_475

omit h in
@[reducible] noncomputable def ec91734_2311_1_497 :
    Nat :=
  Nat.mul (nat_lit 69) ec91734_2311_1_476

omit h in
@[reducible] noncomputable def ec91734_2311_1_498 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec91734_2311_1_475

omit h in
@[reducible] noncomputable def ec91734_2311_1_505 :
    Nat :=
  ec91734_2311_1_364 ec91734_2311_1_319

omit h in
@[reducible] noncomputable def ec91734_2311_1_506 :
    Nat :=
  ec91734_2311_1_471 ec91734_2311_1_70

omit h in
@[reducible] noncomputable def ec91734_2311_1_510 :
    Nat :=
  Nat.mul (nat_lit 6) ec91734_2311_1_486

omit h in
@[reducible] noncomputable def ec91734_2311_1_511 :
    Nat :=
  ec91734_2311_1_361 ec91734_2311_1_319

omit h in
@[reducible] noncomputable def ec91734_2311_1_512 :
    Nat :=
  ec91734_2311_1_470 ec91734_2311_1_70

omit h in
@[reducible] noncomputable def ec91734_2311_1_526 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 807631871)) ec91734_2311_1_491

omit h in
@[reducible] noncomputable def ec91734_2311_1_527 :
    Nat :=
  ec91734_2311_1_471 ec91734_2311_1_91

omit h in
@[reducible] noncomputable def ec91734_2311_1_528 :
    Nat :=
  ec91734_2311_1_361 ec91734_2311_1_333

omit h in
@[reducible] noncomputable def ec91734_2311_1_529 :
    Nat :=
  ec91734_2311_1_470 ec91734_2311_1_91

omit h in
@[reducible] noncomputable def ec91734_2311_1_530 :
    Nat :=
  Nat.mul (nat_lit 6) ec91734_2311_1_511

omit h in
@[reducible] noncomputable def ec91734_2311_1_533 :
    Nat :=
  Nat.mul (nat_lit 256) ec91734_2311_1_505

omit h in
@[reducible] noncomputable def ec91734_2311_1_536 :
    Nat :=
  Nat.mul (nat_lit 100) ec91734_2311_1_506

omit h in
@[reducible] noncomputable def ec91734_2311_1_537 :
    Nat :=
  ec91734_2311_1_364 ec91734_2311_1_333

omit h in
@[reducible] noncomputable def ec91734_2311_1_542 :
    Nat :=
  Nat.mul (nat_lit 594) ec91734_2311_1_512

omit h in
@[reducible] noncomputable def ec91734_2311_1_548 :
    Nat :=
  ec91734_2311_1_471 ec91734_2311_1_168

omit h in
@[reducible] noncomputable def ec91734_2311_1_550 :
    Nat :=
  ec91734_2311_1_470 ec91734_2311_1_168

omit h in
@[reducible] noncomputable def ec91734_2311_1_552 :
    Nat :=
  Nat.mul (nat_lit 6) ec91734_2311_1_529

omit h in
@[reducible] noncomputable def ec91734_2311_1_564 :
    Nat :=
  ec91734_2311_1_471 ec91734_2311_1_190

omit h in
@[reducible] noncomputable def ec91734_2311_1_565 :
    Nat :=
  ec91734_2311_1_470 ec91734_2311_1_190

omit h in
@[reducible] noncomputable def ec91734_2311_1_568 :
    Nat :=
  ec91734_2311_1_471 ec91734_2311_1_267

omit h in
@[reducible] noncomputable def ec91734_2311_1_571 :
    Nat :=
  ec91734_2311_1_470 ec91734_2311_1_267

omit h in
@[reducible] noncomputable def ec91734_2311_1_580 :
    Nat :=
  Nat.mul (nat_lit 256) ec91734_2311_1_568

omit h in
@[reducible] noncomputable def ec91734_2311_1_581 :
    Nat :=
  ec91734_2311_1_470 ec91734_2311_1_298

omit h in
@[reducible] noncomputable def ec91734_2311_1_582 :
    Nat :=
  ec91734_2311_1_471 ec91734_2311_1_298

omit h in
@[reducible] noncomputable def ec91734_2311_1_583 :
    Nat :=
  Nat.mul (nat_lit 6) ec91734_2311_1_571

omit h in
@[reducible] noncomputable def ec91734_2311_1_590 :
    Nat :=
  ec91734_2311_1_470 ec91734_2311_1_307

omit h in
@[reducible] noncomputable def ec91734_2311_1_591 :
    Nat :=
  ec91734_2311_1_471 ec91734_2311_1_307

omit h in
@[reducible] noncomputable def ec91734_2311_1_601 :
    Nat :=
  Nat.add ec91734_2311_1_375 ec91734_2311_1_422

omit h in
@[reducible] noncomputable def ec91734_2311_1_604 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91734_2311_1_590

omit h in
@[reducible] noncomputable def ec91734_2311_1_613 :
    Nat :=
  ec91734_2311_1_470 ec91734_2311_1_321

omit h in
@[reducible] noncomputable def ec91734_2311_1_617 :
    Nat :=
  ec91734_2311_1_471 ec91734_2311_1_321

omit h in
@[reducible] noncomputable def ec91734_2311_1_627 :
    Nat :=
  Nat.mul (nat_lit 300) ec91734_2311_1_613

omit h in
@[reducible] noncomputable def ec91734_2311_1_628 :
    Nat :=
  ec91734_2311_1_471 ec91734_2311_1_337

omit h in
@[reducible] noncomputable def ec91734_2311_1_629 :
    Nat :=
  ec91734_2311_1_470 ec91734_2311_1_337

omit h in
@[reducible] noncomputable def ec91734_2311_1_637 :
    Nat :=
  ec91734_2311_1_18 ec91734_2311_1_601

omit h in
@[reducible] noncomputable def ec91734_2311_1_642 :
    Nat :=
  ec91734_2311_1_471 ec91734_2311_1_359

omit h in
@[reducible] noncomputable def ec91734_2311_1_643 :
    Nat :=
  ec91734_2311_1_470 ec91734_2311_1_359

omit h in
@[reducible] noncomputable def ec91734_2311_1_649 :
    Nat :=
  Nat.add ec91734_2311_1_454 ec91734_2311_1_389

omit h in
@[reducible] noncomputable def ec91734_2311_1_651 :
    Nat :=
  ec91734_2311_1_470 ec91734_2311_1_372

omit h in
@[reducible] noncomputable def ec91734_2311_1_652 :
    Nat :=
  Nat.mul (nat_lit 20) ec91734_2311_1_642

omit h in
@[reducible] noncomputable def ec91734_2311_1_658 :
    Nat :=
  Nat.add ec91734_2311_1_472 ec91734_2311_1_380

omit h in
@[reducible] noncomputable def ec91734_2311_1_659 :
    Nat :=
  ec91734_2311_1_471 ec91734_2311_1_388

omit h in
@[reducible] noncomputable def ec91734_2311_1_663 :
    Nat :=
  ec91734_2311_1_470 ec91734_2311_1_388

omit h in
theorem ec91734_2311_1_665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (ec91734_2311_1_398 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91734_2311_1_398 P)).1 (ec91734_2311_1_10 P).2

omit h in
@[reducible] noncomputable def ec91734_2311_1_667 :
    Nat :=
  ec91734_2311_1_3 ec91734_2311_1_649

omit h in
@[reducible] noncomputable def ec91734_2311_1_674 :
    Nat :=
  ec91734_2311_1_471 ec91734_2311_1_410

omit h in
@[reducible] noncomputable def ec91734_2311_1_675 :
    Nat :=
  Nat.mul (nat_lit 5) ec91734_2311_1_663

omit h in
@[reducible] noncomputable def ec91734_2311_1_677 :
    Nat :=
  ec91734_2311_1_470 ec91734_2311_1_410

omit h in
@[reducible] noncomputable def ec91734_2311_1_679 :
    Nat :=
  ec91734_2311_1_18 ec91734_2311_1_658

omit h in
@[reducible] noncomputable def ec91734_2311_1_680 :
    Nat → Nat :=
  Nat.add ec91734_2311_1_677

omit h in
@[reducible] noncomputable def ec91734_2311_1_682 :
    Nat :=
  Nat.add ec91734_2311_1_425 ec91734_2311_1_464

omit h in
@[reducible] noncomputable def ec91734_2311_1_685 :
    Nat :=
  ec91734_2311_1_470 ec91734_2311_1_423

omit h in
@[reducible] noncomputable def ec91734_2311_1_686 :
    Nat :=
  ec91734_2311_1_471 ec91734_2311_1_423

omit h in
theorem ec91734_2311_1_687 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real Real.instLE u (ec91734_2311_1_173 (ec91734_2311_1_403 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ @And.right (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 387) (@instOfNatAtLeastTwo.{0} Real (nat_lit 387) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 386) (instOfNatNat (nat_lit 386))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 385) (instOfNatNat (nat_lit 385)))))))) u) (@LE.le.{0} Real Real.instLE u (ec91734_2311_1_173 (ec91734_2311_1_403 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P))) h

omit h in
@[reducible] noncomputable def ec91734_2311_1_690 :
    Nat :=
  ec91734_2311_1_470 ec91734_2311_1_437

omit h in
@[reducible] noncomputable def ec91734_2311_1_691 :
    Nat :=
  ec91734_2311_1_471 ec91734_2311_1_437

omit h in
@[reducible] noncomputable def ec91734_2311_1_694 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6278)) ec91734_2311_1_682

omit h in
@[reducible] noncomputable def ec91734_2311_1_696 :
    Nat :=
  Nat.add ec91734_2311_1_460 ec91734_2311_1_452

omit h in
@[reducible] noncomputable def ec91734_2311_1_698 :
    Nat :=
  ec91734_2311_1_471 ec91734_2311_1_451

omit h in
@[reducible] noncomputable def ec91734_2311_1_699 :
    Nat :=
  ec91734_2311_1_470 ec91734_2311_1_451

omit h in
@[reducible] noncomputable def ec91734_2311_1_718 :
    Nat :=
  ec91734_2311_1_3 ec91734_2311_1_696

omit h in
@[reducible] noncomputable def ec91734_2311_1_723 :
    Nat :=
  Nat.add ec91734_2311_1_453 ec91734_2311_1_485

omit h in
@[reducible] noncomputable def ec91734_2311_1_731 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 191999)) ec91734_2311_1_723

omit h in
@[reducible] noncomputable def ec91734_2311_1_736 :
    Nat :=
  Nat.add ec91734_2311_1_467 ec91734_2311_1_533

omit h in
@[reducible] noncomputable def ec91734_2311_1_739 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 749)) ec91734_2311_1_736

omit h in
@[reducible] noncomputable def ec91734_2311_1_740 :
    Nat :=
  Nat.add ec91734_2311_1_497 ec91734_2311_1_536

omit h in
@[reducible] noncomputable def ec91734_2311_1_742 :
    Nat :=
  Nat.add ec91734_2311_1_512 ec91734_2311_1_527

omit h in
@[reducible] noncomputable def ec91734_2311_1_743 :
    Nat :=
  Nat.add ec91734_2311_1_510 ec91734_2311_1_528

omit h in
@[reducible] noncomputable def ec91734_2311_1_746 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 11750399)) ec91734_2311_1_740

omit h in
@[reducible] noncomputable def ec91734_2311_1_747 :
    Nat :=
  Nat.add ec91734_2311_1_564 ec91734_2311_1_498

omit h in
@[reducible] noncomputable def ec91734_2311_1_748 :
    Nat :=
  Nat.add ec91734_2311_1_530 ec91734_2311_1_537

omit h in
@[reducible] noncomputable def ec91734_2311_1_749 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 353894399)) ec91734_2311_1_742

omit h in
@[reducible] noncomputable def ec91734_2311_1_750 :
    Nat :=
  ec91734_2311_1_18 ec91734_2311_1_748

omit h in
@[reducible] noncomputable def ec91734_2311_1_751 :
    Nat :=
  Nat.add ec91734_2311_1_552 ec91734_2311_1_550

omit h in
@[reducible] noncomputable def ec91734_2311_1_764 :
    Nat :=
  Nat.add ec91734_2311_1_542 ec91734_2311_1_580

omit h in
@[reducible] noncomputable def ec91734_2311_1_765 :
    Nat :=
  Nat.add ec91734_2311_1_583 ec91734_2311_1_548

omit h in
@[reducible] noncomputable def ec91734_2311_1_767 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1382399)) ec91734_2311_1_764

omit h in
@[reducible] noncomputable def ec91734_2311_1_768 :
    Nat :=
  Nat.add ec91734_2311_1_565 ec91734_2311_1_582

omit h in
@[reducible] noncomputable def ec91734_2311_1_770 :
    Nat :=
  ec91734_2311_1_0 ec91734_2311_1_765

omit h in
@[reducible] noncomputable def ec91734_2311_1_773 :
    Nat :=
  ec91734_2311_1_9 ec91734_2311_1_768

omit h in
@[reducible] noncomputable def ec91734_2311_1_774 :
    Nat :=
  Nat.add ec91734_2311_1_442 ec91734_2311_1_694

omit h in
@[reducible] noncomputable def ec91734_2311_1_780 :
    Nat :=
  Nat.add ec91734_2311_1_489 ec91734_2311_1_686

omit h in
@[reducible] noncomputable def ec91734_2311_1_784 :
    Nat :=
  ec91734_2311_1_0 ec91734_2311_1_780

omit h in
@[reducible] noncomputable def ec91734_2311_1_786 :
    Nat :=
  Nat.add ec91734_2311_1_627 ec91734_2311_1_591

omit h in
@[reducible] noncomputable def ec91734_2311_1_789 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 196607)) ec91734_2311_1_786

omit h in
@[reducible] noncomputable def ec91734_2311_1_793 :
    Nat :=
  Nat.add ec91734_2311_1_643 ec91734_2311_1_628

omit h in
@[reducible] noncomputable def ec91734_2311_1_794 :
    Nat :=
  ec91734_2311_1_680 ec91734_2311_1_581

omit h in
@[reducible] noncomputable def ec91734_2311_1_798 :
    Nat :=
  ec91734_2311_1_30 ec91734_2311_1_793

omit h in
@[reducible] noncomputable def ec91734_2311_1_799 :
    Nat :=
  ec91734_2311_1_9 ec91734_2311_1_794

omit h in
@[reducible] noncomputable def ec91734_2311_1_803 :
    Nat :=
  Nat.add ec91734_2311_1_743 ec91734_2311_1_477

omit h in
@[reducible] noncomputable def ec91734_2311_1_805 :
    Nat :=
  Nat.add ec91734_2311_1_651 ec91734_2311_1_659

omit h in
@[reducible] noncomputable def ec91734_2311_1_806 :
    Nat :=
  Nat.add ec91734_2311_1_690 ec91734_2311_1_617

omit h in
@[reducible] noncomputable def ec91734_2311_1_809 :
    Nat :=
  ec91734_2311_1_680 ec91734_2311_1_652

omit h in
@[reducible] noncomputable def ec91734_2311_1_810 :
    Nat :=
  ec91734_2311_1_0 ec91734_2311_1_806

omit h in
@[reducible] noncomputable def ec91734_2311_1_811 :
    Nat :=
  ec91734_2311_1_30 ec91734_2311_1_805

omit h in
@[reducible] noncomputable def ec91734_2311_1_812 :
    Nat :=
  ec91734_2311_1_18 ec91734_2311_1_803

omit h in
@[reducible] noncomputable def ec91734_2311_1_814 :
    Nat :=
  Nat.add ec91734_2311_1_629 ec91734_2311_1_698

omit h in
@[reducible] noncomputable def ec91734_2311_1_817 :
    Nat :=
  Nat.add ec91734_2311_1_675 ec91734_2311_1_674

omit h in
@[reducible] noncomputable def ec91734_2311_1_820 :
    Nat :=
  ec91734_2311_1_30 ec91734_2311_1_814

omit h in
@[reducible] noncomputable def ec91734_2311_1_821 :
    Nat :=
  Nat.add ec91734_2311_1_699 ec91734_2311_1_647

omit h in
@[reducible] noncomputable def ec91734_2311_1_822 :
    Nat :=
  Nat.add ec91734_2311_1_751 ec91734_2311_1_488

omit h in
@[reducible] noncomputable def ec91734_2311_1_823 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec91734_2311_1_817

omit h in
@[reducible] noncomputable def ec91734_2311_1_827 :
    Nat :=
  ec91734_2311_1_0 ec91734_2311_1_822

omit h in
@[reducible] noncomputable def ec91734_2311_1_828 :
    Nat :=
  ec91734_2311_1_30 ec91734_2311_1_821

omit h in
@[reducible] noncomputable def ec91734_2311_1_829 :
    Nat :=
  Nat.add ec91734_2311_1_685 ec91734_2311_1_691

omit h in
@[reducible] noncomputable def ec91734_2311_1_831 :
    Nat :=
  ec91734_2311_1_0 ec91734_2311_1_829

omit h in
@[reducible] noncomputable def ec91734_2311_1_834 :
    Nat :=
  Nat.add ec91734_2311_1_604 ec91734_2311_1_747

omit h in
@[reducible] noncomputable def ec91734_2311_1_835 :
    Nat :=
  ec91734_2311_1_9 ec91734_2311_1_834

omit h in
@[reducible] noncomputable def ec91734_2311_1_840 :
    Nat :=
  Nat.add ec91734_2311_1_718 ec91734_2311_1_731

omit h in
@[reducible] noncomputable def ec91734_2311_1_854 :
    Nat :=
  Nat.add ec91734_2311_1_681 ec91734_2311_1_772

omit h in
@[reducible] noncomputable def ec91734_2311_1_857 :
    Nat :=
  Nat.add ec91734_2311_1_820 ec91734_2311_1_526

omit h in
@[reducible] noncomputable def ec91734_2311_1_864 :
    Nat :=
  Nat.add ec91734_2311_1_739 ec91734_2311_1_774

omit h in
@[reducible] noncomputable def ec91734_2311_1_866 :
    Nat :=
  Nat.add ec91734_2311_1_746 ec91734_2311_1_773

omit h in
@[reducible] noncomputable def ec91734_2311_1_867 :
    Nat :=
  Nat.add ec91734_2311_1_749 ec91734_2311_1_770

omit h in
@[reducible] noncomputable def ec91734_2311_1_875 :
    Nat :=
  Nat.add ec91734_2311_1_667 ec91734_2311_1_840

omit h in
@[reducible] noncomputable def ec91734_2311_1_877 :
    Nat :=
  Nat.add ec91734_2311_1_812 ec91734_2311_1_750

omit h in
@[reducible] noncomputable def ec91734_2311_1_878 :
    Nat :=
  Nat.add ec91734_2311_1_637 ec91734_2311_1_854

omit h in
@[reducible] noncomputable def ec91734_2311_1_881 :
    Nat :=
  Nat.add ec91734_2311_1_799 ec91734_2311_1_784

omit h in
@[reducible] noncomputable def ec91734_2311_1_883 :
    Nat :=
  Nat.add ec91734_2311_1_789 ec91734_2311_1_798

omit h in
@[reducible] noncomputable def ec91734_2311_1_886 :
    Nat :=
  Nat.add ec91734_2311_1_767 ec91734_2311_1_831

omit h in
@[reducible] noncomputable def ec91734_2311_1_890 :
    Nat :=
  Nat.add ec91734_2311_1_809 ec91734_2311_1_823

omit h in
@[reducible] noncomputable def ec91734_2311_1_893 :
    Nat :=
  Nat.add ec91734_2311_1_810 ec91734_2311_1_828

omit h in
@[reducible] noncomputable def ec91734_2311_1_902 :
    Nat :=
  Nat.add ec91734_2311_1_679 ec91734_2311_1_877

omit h in
@[reducible] noncomputable def ec91734_2311_1_920 :
    Nat :=
  Nat.add ec91734_2311_1_827 ec91734_2311_1_867

omit h in
theorem ec91734_2311_1_922 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_903 P) ec91734_2311_1_330 ec91734_2311_1_450 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_903 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec91734_2311_1_330) (Nat.mul n ec91734_2311_1_450) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_909 P ec91734_2311_1_330 ec91734_2311_1_450

omit h in
@[reducible] noncomputable def ec91734_2311_1_926 :
    Nat :=
  Nat.add ec91734_2311_1_857 ec91734_2311_1_866

omit h in
@[reducible] noncomputable def ec91734_2311_1_932 :
    Nat :=
  Nat.add ec91734_2311_1_811 ec91734_2311_1_890

omit h in
@[reducible] noncomputable def ec91734_2311_1_933 :
    Nat :=
  Nat.add ec91734_2311_1_864 ec91734_2311_1_875

omit h in
@[reducible] noncomputable def ec91734_2311_1_935 :
    Nat :=
  Nat.add ec91734_2311_1_835 ec91734_2311_1_893

omit h in
@[reducible] noncomputable def ec91734_2311_1_941 :
    Nat :=
  Nat.add ec91734_2311_1_902 ec91734_2311_1_878

omit h in
@[reducible] noncomputable def ec91734_2311_1_945 :
    Nat :=
  Nat.add ec91734_2311_1_881 ec91734_2311_1_920

omit h in
@[reducible] noncomputable def ec91734_2311_1_949 :
    Nat :=
  Nat.add ec91734_2311_1_883 ec91734_2311_1_932

omit h in
@[reducible] noncomputable def ec91734_2311_1_965 :
    Nat :=
  Nat.add ec91734_2311_1_886 ec91734_2311_1_935

omit h in
@[reducible] noncomputable def ec91734_2311_1_985 :
    Nat :=
  Nat.add ec91734_2311_1_926 ec91734_2311_1_949

omit h in
@[reducible] noncomputable def ec91734_2311_1_987 :
    Nat :=
  Nat.add ec91734_2311_1_945 ec91734_2311_1_965

omit h in
theorem ec91734_2311_1_988 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2311_1_368 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec91734_2311_1_68 ec91734_2311_1_487 (Nat.add ec91734_2311_1_238 ec91734_2311_1_316) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2311_1_368 (nat_lit 0) (ec91734_2311_1_84 ec91734_2311_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec91734_2311_1_561) (ec91734_2311_1_556 ec91734_2311_1_6 ec91734_2311_1_368 ec91734_2311_1_205 ec91734_2311_1_554) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91734_2311_1_561 ec91734_2311_1_238 ec91734_2311_1_316 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91734_2311_1_561 ec91734_2311_1_154 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91734_2311_1_561 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2311_1_77 (nat_lit 0) ec91734_2311_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec91734_2311_1_561) (ec91734_2311_1_557 (nat_lit 1) ec91734_2311_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec91734_2311_1_818) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91734_2311_1_561 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec91734_2311_1_77) ec91734_2311_1_368 ec91734_2311_1_149 ec91734_2311_1_182 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_2311_1_561 ec91734_2311_1_77 ec91734_2311_1_92 (nat_lit 1000000) (ec91734_2311_1_556 (nat_lit 1) ec91734_2311_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec91734_2311_1_818)) (ec91734_2311_1_557 ec91734_2311_1_6 ec91734_2311_1_368 ec91734_2311_1_205 ec91734_2311_1_554) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec91734_2311_1_368 ec91734_2311_1_77 Bool.false (nat_lit 1000000) (nat_lit 0) ec91734_2311_1_357)))

omit h in
theorem ec91734_2311_1_989 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2311_1_54 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2311_1_368 (ec91734_2311_1_54 P) ec91734_2311_1_988 (ec91734_2311_1_397 P)

omit h in
theorem ec91734_2311_1_990 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91734_2311_1_368) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2311_1_54 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec91734_2311_1_368 (ec91734_2311_1_54 P) (ec91734_2311_1_397 P) ec91734_2311_1_988

omit h in
theorem ec91734_2311_1_991 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2311_1_54 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2311_1_2 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91734_2311_1_54 P) (ec91734_2311_1_2 P) (ec91734_2311_1_16 P) (ec91734_2311_1_989 P)

omit h in
theorem ec91734_2311_1_995 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) ec91734_2311_1_451 (ec91734_2311_1_946 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_956 P u ec91734_2311_1_451 (ec91734_2311_1_50 P u) (ec91734_2311_1_946 P) (ec91734_2311_1_952 P u)

omit h in
theorem ec91734_2311_1_999 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) ec91734_2311_1_437 (ec91734_2311_1_942 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_956 P u ec91734_2311_1_437 (ec91734_2311_1_102 P) (ec91734_2311_1_942 P) (ec91734_2311_1_995 P u)

omit h in
theorem ec91734_2311_1_1000 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P)) ec91734_2311_1_330 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2311_1_355 ec91734_2311_1_214) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_905 P ec91734_2311_1_214 ec91734_2311_1_330 (ec91734_2311_1_771 P) (ec91734_2311_1_998 P)

omit h in
theorem ec91734_2311_1_1002 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2311_1_330) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2311_1_355 ec91734_2311_1_214) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_904 P ec91734_2311_1_214 ec91734_2311_1_330 (ec91734_2311_1_771 P) (ec91734_2311_1_998 P)

omit h in
theorem ec91734_2311_1_1007 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) ec91734_2311_1_423 (ec91734_2311_1_938 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_956 P u ec91734_2311_1_423 ec91734_2311_1_385 (ec91734_2311_1_938 P) (ec91734_2311_1_999 P u)

omit h in
theorem ec91734_2311_1_1012 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2311_1_66 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2311_1_468 ec91734_2311_1_410) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_954 P u ec91734_2311_1_410 (ec91734_2311_1_66 P) (ec91734_2311_1_936 P) (ec91734_2311_1_1007 P u)

omit h in
theorem ec91734_2311_1_1013 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) ec91734_2311_1_410 (ec91734_2311_1_936 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_956 P u ec91734_2311_1_410 (ec91734_2311_1_66 P) (ec91734_2311_1_936 P) (ec91734_2311_1_1007 P u)

omit h in
theorem ec91734_2311_1_1014 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) ec91734_2311_1_388 (ec91734_2311_1_927 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_956 P u ec91734_2311_1_388 (ec91734_2311_1_391 P) (ec91734_2311_1_927 P) (ec91734_2311_1_1013 P u)

omit h in
theorem ec91734_2311_1_1016 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) ec91734_2311_1_372 (ec91734_2311_1_919 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_956 P u ec91734_2311_1_372 (ec91734_2311_1_412 P) (ec91734_2311_1_919 P) (ec91734_2311_1_1014 P u)

omit h in
theorem ec91734_2311_1_1018 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) ec91734_2311_1_359 (ec91734_2311_1_892 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_956 P u ec91734_2311_1_359 (ec91734_2311_1_443 P) (ec91734_2311_1_892 P) (ec91734_2311_1_1016 P u)

omit h in
theorem ec91734_2311_1_1020 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) ec91734_2311_1_337 (ec91734_2311_1_870 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_956 P u ec91734_2311_1_337 (ec91734_2311_1_458 P) (ec91734_2311_1_870 P) (ec91734_2311_1_1018 P u)

omit h in
theorem ec91734_2311_1_1022 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) ec91734_2311_1_840 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) (Nat.add ec91734_2311_1_667 ec91734_2311_1_840) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_910 P ec91734_2311_1_667 ec91734_2311_1_840 Bool.false Bool.false (ec91734_2311_1_912 P ec91734_2311_1_649 Bool.false (nat_lit 639) (ec91734_2311_1_908 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 280) (ec91734_2311_1_69 P)) (ec91734_2311_1_344 P) ec91734_2311_1_454 ec91734_2311_1_389 (ec91734_2311_1_906 P (ec91734_2311_1_69 P) ec91734_2311_1_433 (nat_lit 280) (ec91734_2311_1_904 P ec91734_2311_1_165 (ec91734_2311_1_69 P) (ec91734_2311_1_741 P) (ec91734_2311_1_1001 P))) (ec91734_2311_1_905 P ec91734_2311_1_5 (ec91734_2311_1_344 P) ec91734_2311_1_432 (ec91734_2311_1_1008 P)) (ec91734_2311_1_282 P).2.1))

omit h in
theorem ec91734_2311_1_1023 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) ec91734_2311_1_772 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) (Nat.add ec91734_2311_1_681 ec91734_2311_1_772) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_910 P ec91734_2311_1_681 ec91734_2311_1_772 Bool.false Bool.false (ec91734_2311_1_912 P ec91734_2311_1_660 Bool.false (nat_lit 31999) (ec91734_2311_1_907 P (ec91734_2311_1_102 P) (ec91734_2311_1_69 P) ec91734_2311_1_420 ec91734_2311_1_436 (ec91734_2311_1_904 P ec91734_2311_1_99 (ec91734_2311_1_102 P) (ec91734_2311_1_693 P) (ec91734_2311_1_1004 P)) (ec91734_2311_1_1003 P) (ec91734_2311_1_991 P)))

omit h in
theorem ec91734_2311_1_1024 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (ec91734_2311_1_50 P u) ec91734_2311_1_698 → @LE.le.{0} Real Real.instLE (ec91734_2311_1_458 P) (ec91734_2311_1_50 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_629 ec91734_2311_1_698) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_961 P u (ec91734_2311_1_458 P) (ec91734_2311_1_50 P u) ec91734_2311_1_629 ec91734_2311_1_698 (ec91734_2311_1_954 P u ec91734_2311_1_337 (ec91734_2311_1_458 P) (ec91734_2311_1_870 P) (ec91734_2311_1_1018 P u))

omit h in
theorem ec91734_2311_1_1025 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (ec91734_2311_1_50 P u) (ec91734_2311_1_412 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_699 ec91734_2311_1_647) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_964 P u (ec91734_2311_1_50 P u) (ec91734_2311_1_412 P) ec91734_2311_1_699 ec91734_2311_1_647 (ec91734_2311_1_954 P u ec91734_2311_1_451 (ec91734_2311_1_50 P u) (ec91734_2311_1_946 P) (ec91734_2311_1_952 P u)) (ec91734_2311_1_953 P u ec91734_2311_1_372 (ec91734_2311_1_412 P) (ec91734_2311_1_919 P) (ec91734_2311_1_1014 P u))

omit h in
theorem ec91734_2311_1_1026 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) ec91734_2311_1_321 (ec91734_2311_1_863 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_956 P u ec91734_2311_1_321 (ec91734_2311_1_69 P) (ec91734_2311_1_863 P) (ec91734_2311_1_1020 P u)

omit h in
theorem ec91734_2311_1_1027 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2311_1_69 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2311_1_468 ec91734_2311_1_321) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_954 P u ec91734_2311_1_321 (ec91734_2311_1_69 P) (ec91734_2311_1_863 P) (ec91734_2311_1_1020 P u)

omit h in
theorem ec91734_2311_1_1028 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) (ec91734_2311_1_69 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2311_1_468 ec91734_2311_1_321) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_953 P u ec91734_2311_1_321 (ec91734_2311_1_69 P) (ec91734_2311_1_863 P) (ec91734_2311_1_1020 P u)

omit h in
theorem ec91734_2311_1_1031 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.mul (Nat.succ (nat_lit 58982399)) ec91734_2311_1_829) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_962 P u ec91734_2311_1_829 Bool.false (nat_lit 58982399) (ec91734_2311_1_961 P u ec91734_2311_1_385 (ec91734_2311_1_102 P) ec91734_2311_1_685 ec91734_2311_1_691 (ec91734_2311_1_954 P u ec91734_2311_1_423 ec91734_2311_1_385 (ec91734_2311_1_938 P) (ec91734_2311_1_999 P u)) (ec91734_2311_1_953 P u ec91734_2311_1_437 (ec91734_2311_1_102 P) (ec91734_2311_1_942 P) (ec91734_2311_1_995 P u)) (ec91734_2311_1_990 P))

omit h in
theorem ec91734_2311_1_1034 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) (Nat.add ec91734_2311_1_812 ec91734_2311_1_750) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_910 P ec91734_2311_1_812 ec91734_2311_1_750 Bool.false Bool.false (ec91734_2311_1_912 P ec91734_2311_1_803 Bool.false (nat_lit 31999) (ec91734_2311_1_908 P ec91734_2311_1_194 ec91734_2311_1_43 ec91734_2311_1_743 ec91734_2311_1_477 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec91734_2311_1_903 P) ec91734_2311_1_82 ec91734_2311_1_44 ec91734_2311_1_510 ec91734_2311_1_528 (ec91734_2311_1_906 P ec91734_2311_1_45 ec91734_2311_1_486 (nat_lit 6) (ec91734_2311_1_904 P ec91734_2311_1_306 ec91734_2311_1_45 (ec91734_2311_1_865 P) (ec91734_2311_1_992 P))) (ec91734_2311_1_904 P ec91734_2311_1_333 ec91734_2311_1_44 (ec91734_2311_1_884 P) (ec91734_2311_1_900 P))) (ec91734_2311_1_905 P ec91734_2311_1_289 ec91734_2311_1_43 (ec91734_2311_1_855 P) (ec91734_2311_1_994 P)) ec91734_2311_1_240)) (ec91734_2311_1_912 P ec91734_2311_1_748 Bool.false (nat_lit 31999) (ec91734_2311_1_908 P ec91734_2311_1_75 ec91734_2311_1_44 ec91734_2311_1_530 ec91734_2311_1_537 (ec91734_2311_1_906 P ec91734_2311_1_37 ec91734_2311_1_511 (nat_lit 6) (ec91734_2311_1_904 P ec91734_2311_1_319 ec91734_2311_1_37 (ec91734_2311_1_874 P) (ec91734_2311_1_983 P))) (ec91734_2311_1_905 P ec91734_2311_1_333 ec91734_2311_1_44 (ec91734_2311_1_884 P) (ec91734_2311_1_900 P)) ec91734_2311_1_140))

omit h in
theorem ec91734_2311_1_1036 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) (Nat.add ec91734_2311_1_375 ec91734_2311_1_422) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_907 P ec91734_2311_1_385 (ec91734_2311_1_102 P) ec91734_2311_1_375 ec91734_2311_1_422 (ec91734_2311_1_904 P (nat_lit 1) ec91734_2311_1_385 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7052924)) (ec91734_2311_1_1009 P)) (ec91734_2311_1_905 P ec91734_2311_1_99 (ec91734_2311_1_102 P) (ec91734_2311_1_693 P) (ec91734_2311_1_1004 P)) (ec91734_2311_1_990 P)

omit h in
theorem ec91734_2311_1_1038 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec91734_2311_1_69 P))) (Nat.mul (nat_lit 300) ec91734_2311_1_613) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_959 P u (ec91734_2311_1_69 P) ec91734_2311_1_613 (nat_lit 300) (ec91734_2311_1_1027 P u)

omit h in
theorem ec91734_2311_1_1039 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) (Nat.mul (Nat.succ (nat_lit 31999)) ec91734_2311_1_601) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_912 P ec91734_2311_1_601 Bool.false (nat_lit 31999) (ec91734_2311_1_1036 P)

omit h in
theorem ec91734_2311_1_1040 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) ec91734_2311_1_307 (ec91734_2311_1_833 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_956 P u ec91734_2311_1_307 (ec91734_2311_1_342 P) (ec91734_2311_1_833 P) (ec91734_2311_1_1026 P u)

omit h in
theorem ec91734_2311_1_1041 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2311_1_342 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2311_1_468 ec91734_2311_1_307) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_954 P u ec91734_2311_1_307 (ec91734_2311_1_342 P) (ec91734_2311_1_833 P) (ec91734_2311_1_1026 P u)

omit h in
theorem ec91734_2311_1_1042 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) (ec91734_2311_1_342 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2311_1_468 ec91734_2311_1_307) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_953 P u ec91734_2311_1_307 (ec91734_2311_1_342 P) (ec91734_2311_1_833 P) (ec91734_2311_1_1026 P u)

omit h in
theorem ec91734_2311_1_1044 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) ec91734_2311_1_854 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) (Nat.add ec91734_2311_1_637 ec91734_2311_1_854) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_910 P ec91734_2311_1_637 ec91734_2311_1_854 Bool.false Bool.false (ec91734_2311_1_1039 P)

omit h in
theorem ec91734_2311_1_1051 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (ec91734_2311_1_342 P) ec91734_2311_1_591 → @Eq.{1} Real (ec91734_2311_1_342 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec91734_2311_1_69 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_627 ec91734_2311_1_591) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_957 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec91734_2311_1_69 P)) (ec91734_2311_1_342 P) ec91734_2311_1_627 ec91734_2311_1_591 (ec91734_2311_1_1038 P u)

omit h in
theorem ec91734_2311_1_1052 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2311_1_342 P))) (Nat.mul (nat_lit 65536) ec91734_2311_1_590) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_959 P u (ec91734_2311_1_342 P) ec91734_2311_1_590 (nat_lit 65536) (ec91734_2311_1_1041 P u)

omit h in
theorem ec91734_2311_1_1053 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) ec91734_2311_1_298 (ec91734_2311_1_802 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_956 P u ec91734_2311_1_298 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec91734_2311_1_802 P) (ec91734_2311_1_1040 P u)

omit h in
theorem ec91734_2311_1_1054 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2311_1_468 ec91734_2311_1_298) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_953 P u ec91734_2311_1_298 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec91734_2311_1_802 P) (ec91734_2311_1_1040 P u)

omit h in
theorem ec91734_2311_1_1055 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2311_1_468 ec91734_2311_1_298) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_954 P u ec91734_2311_1_298 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec91734_2311_1_802 P) (ec91734_2311_1_1040 P u)

omit h in
theorem ec91734_2311_1_1056 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec91734_2311_1_344 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2311_1_339 P) ec91734_2311_1_354) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) (Nat.add ec91734_2311_1_386 ec91734_2311_1_717) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_907 P (ec91734_2311_1_344 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2311_1_339 P) ec91734_2311_1_354) ec91734_2311_1_386 ec91734_2311_1_717 (ec91734_2311_1_904 P ec91734_2311_1_5 (ec91734_2311_1_344 P) ec91734_2311_1_432 (ec91734_2311_1_1008 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_2311_1_903 P) (ec91734_2311_1_339 P) ec91734_2311_1_354 ec91734_2311_1_461 ec91734_2311_1_469 (ec91734_2311_1_905 P ec91734_2311_1_277 (ec91734_2311_1_339 P) (ec91734_2311_1_824 P) (ec91734_2311_1_996 P)) (ec91734_2311_1_922 P (nat_lit 15) (ec91734_2311_1_1000 P)))

omit h in
theorem ec91734_2311_1_1057 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_2311_1_458 P) (ec91734_2311_1_50 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_629 ec91734_2311_1_698) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1024 P u (ec91734_2311_1_953 P u ec91734_2311_1_451 (ec91734_2311_1_50 P u) (ec91734_2311_1_946 P) (ec91734_2311_1_952 P u))

omit h in
theorem ec91734_2311_1_1058 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_629 ec91734_2311_1_698) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2311_1_1057 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91734_2311_1_441 P) (ec91734_2311_1_19 P u) (ec91734_2311_1_40 P u h) (ec91734_2311_1_446 P))

omit h in
theorem ec91734_2311_1_1061 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2311_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2311_1_468 ec91734_2311_1_267) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_954 P u ec91734_2311_1_267 ec91734_2311_1_37 (ec91734_2311_1_775 P) (ec91734_2311_1_1053 P u)

omit h in
theorem ec91734_2311_1_1062 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) ec91734_2311_1_267 (ec91734_2311_1_775 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_956 P u ec91734_2311_1_267 ec91734_2311_1_37 (ec91734_2311_1_775 P) (ec91734_2311_1_1053 P u)

omit h in
theorem ec91734_2311_1_1063 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) ec91734_2311_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2311_1_468 ec91734_2311_1_267) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_953 P u ec91734_2311_1_267 ec91734_2311_1_37 (ec91734_2311_1_775 P) (ec91734_2311_1_1053 P u)

omit h in
theorem ec91734_2311_1_1064 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2311_1_325 P) ec91734_2311_1_138) ec91734_2311_1_747 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2311_1_342 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2311_1_325 P) ec91734_2311_1_138) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_604 ec91734_2311_1_747) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_964 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2311_1_342 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2311_1_325 P) ec91734_2311_1_138) ec91734_2311_1_604 ec91734_2311_1_747 (ec91734_2311_1_1052 P u)

omit h in
theorem ec91734_2311_1_1068 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.mul (Nat.succ (nat_lit 19)) ec91734_2311_1_814) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2311_1_962 P u ec91734_2311_1_814 Bool.false (nat_lit 19) (ec91734_2311_1_1058 P u h)

omit h in
theorem ec91734_2311_1_1071 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_2311_1_37)) (Nat.mul (nat_lit 6) ec91734_2311_1_571) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_959 P u ec91734_2311_1_37 ec91734_2311_1_571 (nat_lit 6) (ec91734_2311_1_1061 P u)

omit h in
theorem ec91734_2311_1_1072 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_2311_1_37) (Nat.mul (nat_lit 256) ec91734_2311_1_568) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_963 P u ec91734_2311_1_37 ec91734_2311_1_568 (nat_lit 256) (ec91734_2311_1_1063 P u)

omit h in
theorem ec91734_2311_1_1073 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) ec91734_2311_1_190 ec91734_2311_1_719 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_956 P u ec91734_2311_1_190 (ec91734_2311_1_325 P) ec91734_2311_1_719 (ec91734_2311_1_1062 P u)

omit h in
theorem ec91734_2311_1_1074 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) (ec91734_2311_1_325 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2311_1_468 ec91734_2311_1_190) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_953 P u ec91734_2311_1_190 (ec91734_2311_1_325 P) ec91734_2311_1_719 (ec91734_2311_1_1062 P u)

omit h in
theorem ec91734_2311_1_1075 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2311_1_325 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2311_1_468 ec91734_2311_1_190) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_954 P u ec91734_2311_1_190 (ec91734_2311_1_325 P) ec91734_2311_1_719 (ec91734_2311_1_1062 P u)

omit h in
theorem ec91734_2311_1_1076 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec91734_2311_1_391 P)) (ec91734_2311_1_66 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_675 ec91734_2311_1_674) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_960 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec91734_2311_1_391 P)) (ec91734_2311_1_66 P) ec91734_2311_1_675 ec91734_2311_1_674 (ec91734_2311_1_959 P u (ec91734_2311_1_391 P) ec91734_2311_1_663 (nat_lit 5) (ec91734_2311_1_954 P u ec91734_2311_1_388 (ec91734_2311_1_391 P) (ec91734_2311_1_927 P) (ec91734_2311_1_1013 P u))) (ec91734_2311_1_953 P u ec91734_2311_1_410 (ec91734_2311_1_66 P) (ec91734_2311_1_936 P) (ec91734_2311_1_1007 P u))

omit h in
theorem ec91734_2311_1_1078 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_675 ec91734_2311_1_674) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1076 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91734_2311_1_391 P) (ec91734_2311_1_66 P) Bool.false (nat_lit 1) (nat_lit 4) (ec91734_2311_1_73 P ec91734_2311_1_285 Bool.false (nat_lit 1) (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec91734_2311_1_241 Bool.false (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 5)))))

omit h in
theorem ec91734_2311_1_1083 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) ec91734_2311_1_526 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_820 ec91734_2311_1_526) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2311_1_958 P u ec91734_2311_1_820 ec91734_2311_1_526 Bool.false Bool.true (ec91734_2311_1_1068 P u h)

omit h in
theorem ec91734_2311_1_1084 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) (Nat.add ec91734_2311_1_718 ec91734_2311_1_731) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_910 P ec91734_2311_1_718 ec91734_2311_1_731 Bool.false Bool.false (ec91734_2311_1_912 P ec91734_2311_1_696 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_2311_1_903 P) (ec91734_2311_1_339 P) (ec91734_2311_1_89 P) ec91734_2311_1_460 ec91734_2311_1_452 (ec91734_2311_1_904 P ec91734_2311_1_277 (ec91734_2311_1_339 P) (ec91734_2311_1_824 P) (ec91734_2311_1_996 P)) (ec91734_2311_1_909 P (ec91734_2311_1_69 P) ec91734_2311_1_436 (nat_lit 230) (ec91734_2311_1_1003 P)) (ec91734_2311_1_284 P))) (ec91734_2311_1_912 P ec91734_2311_1_723 Bool.false (nat_lit 191999) (ec91734_2311_1_908 P ec91734_2311_1_330 ec91734_2311_1_45 ec91734_2311_1_453 ec91734_2311_1_485 (ec91734_2311_1_1002 P) (ec91734_2311_1_905 P ec91734_2311_1_306 ec91734_2311_1_45 (ec91734_2311_1_865 P) (ec91734_2311_1_992 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))

omit h in
theorem ec91734_2311_1_1086 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) ec91734_2311_1_44 ec91734_2311_1_548 → @Eq.{1} Real ec91734_2311_1_44 ec91734_2311_1_75 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_583 ec91734_2311_1_548) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_957 P u ec91734_2311_1_75 ec91734_2311_1_44 ec91734_2311_1_583 ec91734_2311_1_548 (ec91734_2311_1_1071 P u)

omit h in
theorem ec91734_2311_1_1087 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) ec91734_2311_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2311_1_468 ec91734_2311_1_168) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_953 P u ec91734_2311_1_168 ec91734_2311_1_44 ec91734_2311_1_641 (ec91734_2311_1_1073 P u)

omit h in
theorem ec91734_2311_1_1088 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) ec91734_2311_1_168 ec91734_2311_1_641 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_956 P u ec91734_2311_1_168 ec91734_2311_1_44 ec91734_2311_1_641 (ec91734_2311_1_1073 P u)

omit h in
theorem ec91734_2311_1_1089 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2311_1_44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2311_1_468 ec91734_2311_1_168) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_954 P u ec91734_2311_1_168 ec91734_2311_1_44 ec91734_2311_1_641 (ec91734_2311_1_1073 P u)

omit h in
theorem ec91734_2311_1_1090 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_2311_1_102 P) (ec91734_2311_1_69 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_690 ec91734_2311_1_617) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_961 P u (ec91734_2311_1_102 P) (ec91734_2311_1_69 P) ec91734_2311_1_690 ec91734_2311_1_617 (ec91734_2311_1_954 P u ec91734_2311_1_437 (ec91734_2311_1_102 P) (ec91734_2311_1_942 P) (ec91734_2311_1_995 P u)) (ec91734_2311_1_1028 P u)

omit h in
theorem ec91734_2311_1_1091 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) ec91734_2311_1_138 ec91734_2311_1_498 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2311_1_325 P) ec91734_2311_1_138) (Nat.add ec91734_2311_1_564 ec91734_2311_1_498) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_2311_1_955 P u) (ec91734_2311_1_325 P) ec91734_2311_1_138 ec91734_2311_1_564 ec91734_2311_1_498 (ec91734_2311_1_1074 P u)

omit h in
theorem ec91734_2311_1_1092 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec91734_2311_1_582 → @LE.le.{0} Real Real.instLE (ec91734_2311_1_325 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_565 ec91734_2311_1_582) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_961 P u (ec91734_2311_1_325 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec91734_2311_1_565 ec91734_2311_1_582 (ec91734_2311_1_1075 P u)

omit h in
theorem ec91734_2311_1_1093 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.mul (Nat.succ (nat_lit 3)) ec91734_2311_1_817) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_962 P u ec91734_2311_1_817 Bool.false (nat_lit 3) (ec91734_2311_1_1078 P u)

omit h in
theorem ec91734_2311_1_1096 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) (Nat.add ec91734_2311_1_442 ec91734_2311_1_694) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_910 P ec91734_2311_1_442 ec91734_2311_1_694 Bool.true Bool.true (ec91734_2311_1_912 P ec91734_2311_1_427 Bool.true (nat_lit 433250) (ec91734_2311_1_911 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2311_1_77 (nat_lit 0) ec91734_2311_1_406 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2311_1_903 P)) (ec91734_2311_1_905 P ec91734_2311_1_46 ec91734_2311_1_77 (ec91734_2311_1_632 P) (ec91734_2311_1_1006 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec91734_2311_1_912 P ec91734_2311_1_682 Bool.true (nat_lit 6278) (ec91734_2311_1_911 P ec91734_2311_1_132 ec91734_2311_1_347 ec91734_2311_1_425 ec91734_2311_1_464 (ec91734_2311_1_906 P ec91734_2311_1_77 ec91734_2311_1_407 (nat_lit 69) (ec91734_2311_1_904 P ec91734_2311_1_46 ec91734_2311_1_77 (ec91734_2311_1_632 P) (ec91734_2311_1_1006 P))) (ec91734_2311_1_922 P (nat_lit 100) (ec91734_2311_1_1000 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

omit h in
theorem ec91734_2311_1_1101 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2311_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2311_1_468 ec91734_2311_1_91) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_954 P u ec91734_2311_1_91 ec91734_2311_1_45 ec91734_2311_1_560 (ec91734_2311_1_1088 P u)

omit h in
theorem ec91734_2311_1_1102 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) ec91734_2311_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2311_1_468 ec91734_2311_1_91) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_953 P u ec91734_2311_1_91 ec91734_2311_1_45 ec91734_2311_1_560 (ec91734_2311_1_1088 P u)

omit h in
theorem ec91734_2311_1_1103 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) ec91734_2311_1_91 ec91734_2311_1_560 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_956 P u ec91734_2311_1_91 ec91734_2311_1_45 ec91734_2311_1_560 (ec91734_2311_1_1088 P u)

omit h in
theorem ec91734_2311_1_1104 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2311_1_412 P) (ec91734_2311_1_391 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_651 ec91734_2311_1_659) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_960 P u (ec91734_2311_1_412 P) (ec91734_2311_1_391 P) ec91734_2311_1_651 ec91734_2311_1_659 (ec91734_2311_1_954 P u ec91734_2311_1_372 (ec91734_2311_1_412 P) (ec91734_2311_1_919 P) (ec91734_2311_1_1014 P u)) (ec91734_2311_1_953 P u ec91734_2311_1_388 (ec91734_2311_1_391 P) (ec91734_2311_1_927 P) (ec91734_2311_1_1013 P u))

omit h in
theorem ec91734_2311_1_1105 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_651 ec91734_2311_1_659) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1104 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91734_2311_1_384 P)).2

omit h in
theorem ec91734_2311_1_1108 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec91734_2311_1_443 P)) (ec91734_2311_1_66 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_677 ec91734_2311_1_652) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_957 P u (ec91734_2311_1_66 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec91734_2311_1_443 P)) ec91734_2311_1_677 ec91734_2311_1_652 (ec91734_2311_1_1012 P u) (ec91734_2311_1_963 P u (ec91734_2311_1_443 P) ec91734_2311_1_642 (nat_lit 20) (ec91734_2311_1_953 P u ec91734_2311_1_359 (ec91734_2311_1_443 P) (ec91734_2311_1_892 P) (ec91734_2311_1_1016 P u)))

omit h in
theorem ec91734_2311_1_1109 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_690 ec91734_2311_1_617) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1090 P u (ec91734_2311_1_991 P)

omit h in
theorem ec91734_2311_1_1110 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2311_1_330) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2311_1_468 ec91734_2311_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_954 P u ec91734_2311_1_70 ec91734_2311_1_330 ec91734_2311_1_328 (ec91734_2311_1_1103 P u)

omit h in
theorem ec91734_2311_1_1111 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) ec91734_2311_1_70 ec91734_2311_1_328 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_956 P u ec91734_2311_1_70 ec91734_2311_1_330 ec91734_2311_1_328 (ec91734_2311_1_1103 P u)

omit h in
theorem ec91734_2311_1_1112 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) ec91734_2311_1_330 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2311_1_468 ec91734_2311_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_953 P u ec91734_2311_1_70 ec91734_2311_1_330 ec91734_2311_1_328 (ec91734_2311_1_1103 P u)

omit h in
theorem ec91734_2311_1_1113 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_2311_1_45)) (Nat.mul (nat_lit 6) ec91734_2311_1_529) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_959 P u ec91734_2311_1_45 ec91734_2311_1_529 (nat_lit 6) (ec91734_2311_1_1101 P u)

omit h in
theorem ec91734_2311_1_1114 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_677 ec91734_2311_1_652) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1108 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91734_2311_1_443 P) (ec91734_2311_1_66 P) Bool.false (nat_lit 1) (nat_lit 19) (ec91734_2311_1_73 P ec91734_2311_1_343 Bool.false (nat_lit 1) (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec91734_2311_1_317 Bool.false (nat_lit 20) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 20)))))

omit h in
theorem ec91734_2311_1_1115 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.mul (Nat.succ (nat_lit 19)) ec91734_2311_1_805) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_962 P u ec91734_2311_1_805 Bool.false (nat_lit 19) (ec91734_2311_1_1105 P u)

omit h in
theorem ec91734_2311_1_1121 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2311_1_43) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2311_1_468 ec91734_2311_1_12) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_954 P u ec91734_2311_1_12 ec91734_2311_1_43 ec91734_2311_1_201 (ec91734_2311_1_1111 P u)

omit h in
theorem ec91734_2311_1_1122 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) ec91734_2311_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2311_1_468 ec91734_2311_1_12) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_953 P u ec91734_2311_1_12 ec91734_2311_1_43 ec91734_2311_1_201 (ec91734_2311_1_1111 P u)

omit h in
theorem ec91734_2311_1_1123 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) ec91734_2311_1_12 ec91734_2311_1_201 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_956 P u ec91734_2311_1_12 ec91734_2311_1_43 ec91734_2311_1_201 (ec91734_2311_1_1111 P u)

omit h in
theorem ec91734_2311_1_1124 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91734_2311_1_330)) (Nat.mul (nat_lit 594) ec91734_2311_1_512) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_959 P u ec91734_2311_1_330 ec91734_2311_1_512 (nat_lit 594) (ec91734_2311_1_1110 P u)

omit h in
theorem ec91734_2311_1_1125 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2311_1_330) (Nat.mul (nat_lit 100) ec91734_2311_1_506) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_963 P u ec91734_2311_1_330 ec91734_2311_1_506 (nat_lit 100) (ec91734_2311_1_1112 P u)

omit h in
theorem ec91734_2311_1_1126 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2311_1_44) ec91734_2311_1_550 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_2311_1_82 ec91734_2311_1_44)) (Nat.add ec91734_2311_1_552 ec91734_2311_1_550) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec91734_2311_1_955 P u) ec91734_2311_1_82 ec91734_2311_1_44 ec91734_2311_1_552 ec91734_2311_1_550 (ec91734_2311_1_1113 P u)

omit h in
theorem ec91734_2311_1_1127 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) ec91734_2311_1_45 ec91734_2311_1_527 → @Eq.{1} Real ec91734_2311_1_45 ec91734_2311_1_330 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_512 ec91734_2311_1_527) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_957 P u ec91734_2311_1_330 ec91734_2311_1_45 ec91734_2311_1_512 ec91734_2311_1_527 (ec91734_2311_1_1110 P u)

omit h in
theorem ec91734_2311_1_1128 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.mul (Nat.succ (nat_lit 58982399)) ec91734_2311_1_806) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_962 P u ec91734_2311_1_806 Bool.false (nat_lit 58982399) (ec91734_2311_1_1109 P u)

omit h in
theorem ec91734_2311_1_1129 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) ec91734_2311_1_823 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_809 ec91734_2311_1_823) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_958 P u ec91734_2311_1_809 ec91734_2311_1_823 Bool.false Bool.false (ec91734_2311_1_1114 P u)

omit h in
theorem ec91734_2311_1_1130 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_666 P) (Nat.add ec91734_2311_1_381 ec91734_2311_1_404) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_1095 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2311_1_666 P) ec91734_2311_1_376 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2311_1_666 P) ec91734_2311_1_385 (ec91734_2311_1_102 P) ec91734_2311_1_227 ec91734_2311_1_269 (ec91734_2311_1_671 P ec91734_2311_1_23 ec91734_2311_1_385 ec91734_2311_1_211 (ec91734_2311_1_862 P)) (ec91734_2311_1_669 P ec91734_2311_1_60 (ec91734_2311_1_102 P) ec91734_2311_1_507 (ec91734_2311_1_668 P)) (ec91734_2311_1_990 P)))

omit h in
theorem ec91734_2311_1_1132 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) ec91734_2311_1_890 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_811 ec91734_2311_1_890) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_958 P u ec91734_2311_1_811 ec91734_2311_1_890 Bool.false Bool.false (ec91734_2311_1_1115 P u)

omit h in
theorem ec91734_2311_1_1136 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2311_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2311_1_468 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_954 P u (nat_lit 1) ec91734_2311_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11954860472)) (ec91734_2311_1_1123 P u)

omit h in
theorem ec91734_2311_1_1137 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) ec91734_2311_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2311_1_468 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_953 P u (nat_lit 1) ec91734_2311_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11954860472)) (ec91734_2311_1_1123 P u)

omit h in
theorem ec91734_2311_1_1138 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) ec91734_2311_1_385 ec91734_2311_1_686 → @Eq.{1} Real ec91734_2311_1_385 ec91734_2311_1_43 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_489 ec91734_2311_1_686) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_957 P u ec91734_2311_1_43 ec91734_2311_1_385 ec91734_2311_1_489 ec91734_2311_1_686 (ec91734_2311_1_1121 P u)

omit h in
theorem ec91734_2311_1_1139 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) ec91734_2311_1_78 ec91734_2311_1_580 → @LE.le.{0} Real Real.instLE ec91734_2311_1_346 ec91734_2311_1_78 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_542 ec91734_2311_1_580) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_961 P u ec91734_2311_1_346 ec91734_2311_1_78 ec91734_2311_1_542 ec91734_2311_1_580 (ec91734_2311_1_1124 P u)

omit h in
theorem ec91734_2311_1_1140 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) ec91734_2311_1_828 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_810 ec91734_2311_1_828) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_958 P u ec91734_2311_1_810 ec91734_2311_1_828 Bool.false Bool.true (ec91734_2311_1_1128 P u)

omit h in
theorem ec91734_2311_1_1141 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2311_1_134 (ec91734_2311_1_162 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_155 (ec91734_2311_1_606 P) ec91734_2311_1_586 ec91734_2311_1_134 (ec91734_2311_1_162 P) ec91734_2311_1_220 ec91734_2311_1_288 (ec91734_2311_1_678 P ec91734_2311_1_77 ec91734_2311_1_174 (nat_lit 3519) (ec91734_2311_1_669 P (nat_lit 1) ec91734_2311_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec91734_2311_1_899 P))) (ec91734_2311_1_673 P (ec91734_2311_1_102 P) ec91734_2311_1_260 (nat_lit 256) (ec91734_2311_1_671 P ec91734_2311_1_60 (ec91734_2311_1_102 P) ec91734_2311_1_507 (ec91734_2311_1_668 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2311_1_1130 P)

omit h in
theorem ec91734_2311_1_1142 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_2311_1_77)) (Nat.mul (nat_lit 69) ec91734_2311_1_476) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_959 P u ec91734_2311_1_77 ec91734_2311_1_476 (nat_lit 69) (ec91734_2311_1_1136 P u)

omit h in
theorem ec91734_2311_1_1143 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91734_2311_1_77) (Nat.mul (nat_lit 1048576) ec91734_2311_1_475) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_963 P u ec91734_2311_1_77 ec91734_2311_1_475 (nat_lit 1048576) (ec91734_2311_1_1137 P u)

omit h in
theorem ec91734_2311_1_1150 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2311_1_66 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_677 ec91734_2311_1_581) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_960 P u (ec91734_2311_1_66 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) ec91734_2311_1_677 ec91734_2311_1_581 (ec91734_2311_1_1012 P u) (ec91734_2311_1_1055 P u)

omit h in
theorem ec91734_2311_1_1151 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_677 ec91734_2311_1_581) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1150 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))

omit h in
theorem ec91734_2311_1_1152 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_524 P) (Nat.add ec91734_2311_1_234 ec91734_2311_1_258) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2311_1_524 P) ec91734_2311_1_134 (ec91734_2311_1_162 P) ec91734_2311_1_234 ec91734_2311_1_258 (ec91734_2311_1_534 P ec91734_2311_1_77 ec91734_2311_1_159 (nat_lit 3519) (ec91734_2311_1_522 P (nat_lit 1) ec91734_2311_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec91734_2311_1_861 P))) (ec91734_2311_1_535 P (ec91734_2311_1_102 P) ec91734_2311_1_210 (nat_lit 256) (ec91734_2311_1_515 P ec91734_2311_1_23 (ec91734_2311_1_102 P) ec91734_2311_1_211 (ec91734_2311_1_792 P))) (ec91734_2311_1_1141 P)

omit h in
theorem ec91734_2311_1_1153 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_524 P) ec91734_2311_1_404 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_524 P) (Nat.add ec91734_2311_1_381 ec91734_2311_1_404) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2311_1_524 P) ec91734_2311_1_381 ec91734_2311_1_404 Bool.true Bool.false (ec91734_2311_1_1152 P)

omit h in
theorem ec91734_2311_1_1154 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2311_1_77 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add (nat_lit 0) ec91734_2311_1_475) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_964 P u OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2311_1_77 (nat_lit 0) ec91734_2311_1_475 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2311_1_955 P u)) (ec91734_2311_1_1137 P u)

omit h in
theorem ec91734_2311_1_1155 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add (nat_lit 0) ec91734_2311_1_475) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1154 P u OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit h in
theorem ec91734_2311_1_1157 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) ec91734_2311_1_347 ec91734_2311_1_536 → @LT.lt.{0} Real Real.instLT ec91734_2311_1_132 ec91734_2311_1_347 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_497 ec91734_2311_1_536) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_964 P u ec91734_2311_1_132 ec91734_2311_1_347 ec91734_2311_1_497 ec91734_2311_1_536 (ec91734_2311_1_1142 P u)

omit h in
theorem ec91734_2311_1_1163 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2311_1_458 P) (ec91734_2311_1_443 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_643 ec91734_2311_1_628) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_957 P u (ec91734_2311_1_443 P) (ec91734_2311_1_458 P) ec91734_2311_1_643 ec91734_2311_1_628 (ec91734_2311_1_954 P u ec91734_2311_1_359 (ec91734_2311_1_443 P) (ec91734_2311_1_892 P) (ec91734_2311_1_1016 P u)) (ec91734_2311_1_953 P u ec91734_2311_1_337 (ec91734_2311_1_458 P) (ec91734_2311_1_870 P) (ec91734_2311_1_1018 P u))

omit h in
theorem ec91734_2311_1_1164 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_643 ec91734_2311_1_628) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1163 P u (ec91734_2311_1_444 P).2

omit h in
theorem ec91734_2311_1_1165 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.mul (Nat.succ (nat_lit 2)) ec91734_2311_1_794) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_962 P u ec91734_2311_1_794 Bool.false (nat_lit 2) (ec91734_2311_1_1151 P u)

omit h in
theorem ec91734_2311_1_1166 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.mul (Nat.succ (nat_lit 807631871)) ec91734_2311_1_491) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_962 P u ec91734_2311_1_491 Bool.true (nat_lit 807631871) (ec91734_2311_1_1155 P u)

omit h in
theorem ec91734_2311_1_1167 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) (Nat.add ec91734_2311_1_679 ec91734_2311_1_877) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_910 P ec91734_2311_1_679 ec91734_2311_1_877 Bool.false Bool.false (ec91734_2311_1_912 P ec91734_2311_1_658 Bool.false (nat_lit 31999) (ec91734_2311_1_908 P ec91734_2311_1_43 ec91734_2311_1_385 ec91734_2311_1_472 ec91734_2311_1_380 (ec91734_2311_1_904 P ec91734_2311_1_289 ec91734_2311_1_43 (ec91734_2311_1_855 P) (ec91734_2311_1_994 P)) (ec91734_2311_1_905 P (nat_lit 1) ec91734_2311_1_385 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7052924)) (ec91734_2311_1_1009 P)) ec91734_2311_1_584)) (ec91734_2311_1_1034 P)

omit h in
theorem ec91734_2311_1_1173 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.mul (Nat.succ (nat_lit 19)) ec91734_2311_1_793) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_962 P u ec91734_2311_1_793 Bool.false (nat_lit 19) (ec91734_2311_1_1164 P u)

omit h in
theorem ec91734_2311_1_1174 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) ec91734_2311_1_784 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_799 ec91734_2311_1_784) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_958 P u ec91734_2311_1_799 ec91734_2311_1_784 Bool.false Bool.false (ec91734_2311_1_1165 P u)

omit h in
theorem ec91734_2311_1_1175 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_524 P) (Nat.add ec91734_2311_1_381 ec91734_2311_1_404) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_1153 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2311_1_524 P) ec91734_2311_1_376 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2311_1_524 P) (ec91734_2311_1_102 P) (ec91734_2311_1_69 P) ec91734_2311_1_227 ec91734_2311_1_269 (ec91734_2311_1_522 P ec91734_2311_1_23 (ec91734_2311_1_102 P) ec91734_2311_1_211 (ec91734_2311_1_792 P)) (ec91734_2311_1_515 P ec91734_2311_1_60 (ec91734_2311_1_69 P) (ec91734_2311_1_358 P) (ec91734_2311_1_514 P)) (ec91734_2311_1_991 P)))

omit h in
theorem ec91734_2311_1_1176 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) ec91734_2311_1_878 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) (Nat.add ec91734_2311_1_902 ec91734_2311_1_878) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_910 P ec91734_2311_1_902 ec91734_2311_1_878 Bool.false Bool.false (ec91734_2311_1_1167 P)

omit h in
theorem ec91734_2311_1_1183 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2311_1_134 (ec91734_2311_1_114 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_155 (ec91734_2311_1_449 P) ec91734_2311_1_586 ec91734_2311_1_134 (ec91734_2311_1_114 P) ec91734_2311_1_220 ec91734_2311_1_288 (ec91734_2311_1_535 P ec91734_2311_1_77 ec91734_2311_1_174 (nat_lit 3519) (ec91734_2311_1_515 P (nat_lit 1) ec91734_2311_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec91734_2311_1_861 P))) (ec91734_2311_1_534 P (ec91734_2311_1_69 P) ec91734_2311_1_260 (nat_lit 256) (ec91734_2311_1_522 P ec91734_2311_1_60 (ec91734_2311_1_69 P) (ec91734_2311_1_358 P) (ec91734_2311_1_514 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2311_1_1175 P)

omit h in
theorem ec91734_2311_1_1187 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) (Nat.add ec91734_2311_1_739 ec91734_2311_1_774) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_910 P ec91734_2311_1_739 ec91734_2311_1_774 Bool.false Bool.true (ec91734_2311_1_912 P ec91734_2311_1_736 Bool.false (nat_lit 749) (ec91734_2311_1_907 P ec91734_2311_1_346 ec91734_2311_1_78 ec91734_2311_1_467 ec91734_2311_1_533 (ec91734_2311_1_906 P ec91734_2311_1_330 ec91734_2311_1_453 (nat_lit 594) (ec91734_2311_1_1002 P)) (ec91734_2311_1_909 P ec91734_2311_1_37 ec91734_2311_1_505 (nat_lit 256) (ec91734_2311_1_905 P ec91734_2311_1_319 ec91734_2311_1_37 (ec91734_2311_1_874 P) (ec91734_2311_1_983 P))) ec91734_2311_1_244)) (ec91734_2311_1_1096 P)

omit h in
theorem ec91734_2311_1_1188 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_2311_1_385 ec91734_2311_1_43 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_489 ec91734_2311_1_686) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1138 P u (ec91734_2311_1_953 P u ec91734_2311_1_423 ec91734_2311_1_385 (ec91734_2311_1_938 P) (ec91734_2311_1_999 P u))

omit h in
theorem ec91734_2311_1_1189 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_489 ec91734_2311_1_686) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1188 P u ec91734_2311_1_584

omit h in
theorem ec91734_2311_1_1192 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_623 P) (Nat.add ec91734_2311_1_198 ec91734_2311_1_248) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2311_1_623 P) ec91734_2311_1_134 (ec91734_2311_1_114 P) ec91734_2311_1_198 ec91734_2311_1_248 (ec91734_2311_1_638 P ec91734_2311_1_77 ec91734_2311_1_158 (nat_lit 3519) (ec91734_2311_1_625 P (nat_lit 1) ec91734_2311_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3474024)) (ec91734_2311_1_885 P))) (ec91734_2311_1_636 P (ec91734_2311_1_69 P) ec91734_2311_1_192 (nat_lit 256) (ec91734_2311_1_633 P ec91734_2311_1_21 (ec91734_2311_1_69 P) ec91734_2311_1_199 (ec91734_2311_1_848 P))) (ec91734_2311_1_1183 P)

omit h in
theorem ec91734_2311_1_1193 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_623 P) (Nat.mul (Nat.succ (nat_lit 229)) ec91734_2311_1_367) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_635 P ec91734_2311_1_367 Bool.true (nat_lit 229) (ec91734_2311_1_1192 P)

omit h in
theorem ec91734_2311_1_1194 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_623 P) ec91734_2311_1_417 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_623 P) (Nat.add ec91734_2311_1_405 ec91734_2311_1_417) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2311_1_623 P) ec91734_2311_1_405 ec91734_2311_1_417 Bool.true Bool.false (ec91734_2311_1_1193 P)

omit h in
theorem ec91734_2311_1_1195 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) ec91734_2311_1_875 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) (Nat.add ec91734_2311_1_864 ec91734_2311_1_875) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_910 P ec91734_2311_1_864 ec91734_2311_1_875 Bool.true Bool.false (ec91734_2311_1_1187 P)

omit h in
theorem ec91734_2311_1_1200 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.mul (Nat.succ (nat_lit 58982399)) ec91734_2311_1_780) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_962 P u ec91734_2311_1_780 Bool.false (nat_lit 58982399) (ec91734_2311_1_1189 P u)

omit h in
theorem ec91734_2311_1_1203 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_623 P) (Nat.add ec91734_2311_1_405 ec91734_2311_1_417) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_1194 P (ec91734_2311_1_635 P ec91734_2311_1_392 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_2311_1_623 P) (ec91734_2311_1_89 P) (ec91734_2311_1_339 P) ec91734_2311_1_270 ec91734_2311_1_273 (ec91734_2311_1_638 P (ec91734_2311_1_69 P) ec91734_2311_1_235 (nat_lit 230) (ec91734_2311_1_625 P ec91734_2311_1_21 (ec91734_2311_1_69 P) ec91734_2311_1_199 (ec91734_2311_1_848 P))) (ec91734_2311_1_633 P ec91734_2311_1_56 (ec91734_2311_1_339 P) (ec91734_2311_1_335 P) (ec91734_2311_1_634 P)) (ec91734_2311_1_284 P)))

omit h in
theorem ec91734_2311_1_1204 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2311_1_342 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec91734_2311_1_69 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_627 ec91734_2311_1_591) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1051 P u (ec91734_2311_1_1042 P u)

omit h in
theorem ec91734_2311_1_1207 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_627 ec91734_2311_1_591) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1204 P u (ec91734_2311_1_62 P ec91734_2311_1_58 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit h in
theorem ec91734_2311_1_1208 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2311_1_143 (ec91734_2311_1_363 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3474024) ec91734_2311_1_109 (ec91734_2311_1_567 P) (Nat.add ec91734_2311_1_405 ec91734_2311_1_417) ec91734_2311_1_143 (ec91734_2311_1_363 P) (Nat.mul (nat_lit 404685) ec91734_2311_1_146) (Nat.mul (nat_lit 128) ec91734_2311_1_268) (ec91734_2311_1_636 P ec91734_2311_1_77 ec91734_2311_1_146 (nat_lit 404685) (ec91734_2311_1_633 P (nat_lit 1) ec91734_2311_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3474024)) (ec91734_2311_1_885 P))) (ec91734_2311_1_638 P (ec91734_2311_1_339 P) ec91734_2311_1_268 (nat_lit 128) (ec91734_2311_1_625 P ec91734_2311_1_56 (ec91734_2311_1_339 P) (ec91734_2311_1_335 P) (ec91734_2311_1_634 P))) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (ec91734_2311_1_1203 P)

omit h in
theorem ec91734_2311_1_1211 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.mul (Nat.succ (nat_lit 196607)) ec91734_2311_1_786) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_962 P u ec91734_2311_1_786 Bool.false (nat_lit 196607) (ec91734_2311_1_1207 P u)

omit h in
theorem ec91734_2311_1_1214 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) (Nat.add ec91734_2311_1_667 ec91734_2311_1_840) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_1022 P (ec91734_2311_1_1084 P)

omit h in
theorem ec91734_2311_1_1215 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_705 P) (Nat.add ec91734_2311_1_197 ec91734_2311_1_301) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_715 P ec91734_2311_1_143 (ec91734_2311_1_363 P) ec91734_2311_1_197 ec91734_2311_1_301 (ec91734_2311_1_713 P ec91734_2311_1_77 ec91734_2311_1_171 (nat_lit 404685) (ec91734_2311_1_701 P (nat_lit 1) ec91734_2311_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 106119299584)) (ec91734_2311_1_915 P))) (ec91734_2311_1_714 P (ec91734_2311_1_339 P) ec91734_2311_1_259 (nat_lit 128) (ec91734_2311_1_702 P ec91734_2311_1_71 (ec91734_2311_1_339 P) (ec91734_2311_1_457 P) (ec91734_2311_1_704 P))) (ec91734_2311_1_1208 P)

omit h in
theorem ec91734_2311_1_1216 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_725 P) (Nat.add ec91734_2311_1_233 ec91734_2311_1_293) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2311_1_725 P) ec91734_2311_1_143 (ec91734_2311_1_363 P) ec91734_2311_1_233 ec91734_2311_1_293 (ec91734_2311_1_733 P ec91734_2311_1_77 ec91734_2311_1_161 (nat_lit 404685) (ec91734_2311_1_724 P (nat_lit 1) ec91734_2311_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1619764)) (ec91734_2311_1_921 P))) (ec91734_2311_1_732 P (ec91734_2311_1_339 P) ec91734_2311_1_257 (nat_lit 128) (ec91734_2311_1_726 P ec91734_2311_1_52 (ec91734_2311_1_339 P) (ec91734_2311_1_492 P) (ec91734_2311_1_728 P))) (ec91734_2311_1_1208 P)

omit h in
theorem ec91734_2311_1_1217 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_705 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec91734_2311_1_395) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_708 P ec91734_2311_1_395 Bool.true (nat_lit 65535) (ec91734_2311_1_1215 P)

omit h in
theorem ec91734_2311_1_1218 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_725 P) ec91734_2311_1_401 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_725 P) (Nat.add ec91734_2311_1_394 ec91734_2311_1_401) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2311_1_725 P) ec91734_2311_1_394 ec91734_2311_1_401 Bool.true Bool.false (ec91734_2311_1_1216 P)

omit h in
theorem ec91734_2311_1_1219 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_705 P) ec91734_2311_1_503 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_705 P) (Nat.add ec91734_2311_1_416 ec91734_2311_1_503) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2311_1_705 P) ec91734_2311_1_416 ec91734_2311_1_503 Bool.true Bool.true (ec91734_2311_1_1217 P)

omit h in
theorem ec91734_2311_1_1220 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) ec91734_2311_1_798 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_789 ec91734_2311_1_798) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_958 P u ec91734_2311_1_789 ec91734_2311_1_798 Bool.false Bool.false (ec91734_2311_1_1211 P u)

omit h in
theorem ec91734_2311_1_1224 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_725 P) (Nat.add ec91734_2311_1_394 ec91734_2311_1_401) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_1218 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2311_1_725 P) ec91734_2311_1_379 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_2311_1_725 P) (ec91734_2311_1_339 P) (ec91734_2311_1_378 P) ec91734_2311_1_247 ec91734_2311_1_229 (ec91734_2311_1_724 P ec91734_2311_1_52 (ec91734_2311_1_339 P) (ec91734_2311_1_492 P) (ec91734_2311_1_728 P)) (ec91734_2311_1_726 P ec91734_2311_1_11 (ec91734_2311_1_378 P) ec91734_2311_1_189 (ec91734_2311_1_876 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg Bool.false (ec91734_2311_1_323 P))))

omit h in
theorem ec91734_2311_1_1229 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_705 P) (Nat.add ec91734_2311_1_416 ec91734_2311_1_503) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_1219 P (ec91734_2311_1_708 P ec91734_2311_1_478 Bool.true (nat_lit 127) (ec91734_2311_1_715 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2311_1_339 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2311_1_323 P) ec91734_2311_1_138) ec91734_2311_1_296 ec91734_2311_1_352 (ec91734_2311_1_713 P (ec91734_2311_1_339 P) ec91734_2311_1_271 (nat_lit 65536) (ec91734_2311_1_701 P ec91734_2311_1_71 (ec91734_2311_1_339 P) (ec91734_2311_1_457 P) (ec91734_2311_1_704 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_2311_1_705 P) (ec91734_2311_1_323 P) ec91734_2311_1_138 ec91734_2311_1_225 ec91734_2311_1_230 (ec91734_2311_1_702 P ec91734_2311_1_13 (ec91734_2311_1_323 P) ec91734_2311_1_224 (ec91734_2311_1_869 P)) (ec91734_2311_1_745 P (nat_lit 1048576) (ec91734_2311_1_929 P))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91734_2311_1_323 P)).2.1 (ec91734_2311_1_35 P ec91734_2311_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 115))).1)))

omit h in
theorem ec91734_2311_1_1232 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_2311_1_325 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_565 ec91734_2311_1_582) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1092 P u (ec91734_2311_1_1054 P u)

omit h in
theorem ec91734_2311_1_1233 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_565 ec91734_2311_1_582) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1232 P u (ec91734_2311_1_10 P).1

omit h in
theorem ec91734_2311_1_1234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2311_1_143 (ec91734_2311_1_396 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1619764) ec91734_2311_1_106 (ec91734_2311_1_688 P) (Nat.add ec91734_2311_1_394 ec91734_2311_1_401) ec91734_2311_1_143 (ec91734_2311_1_396 P) (Nat.mul (nat_lit 404685) ec91734_2311_1_176) (Nat.mul (nat_lit 128) ec91734_2311_1_209) (ec91734_2311_1_732 P ec91734_2311_1_77 ec91734_2311_1_176 (nat_lit 404685) (ec91734_2311_1_726 P (nat_lit 1) ec91734_2311_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1619764)) (ec91734_2311_1_921 P))) (ec91734_2311_1_733 P (ec91734_2311_1_378 P) ec91734_2311_1_209 (nat_lit 128) (ec91734_2311_1_724 P ec91734_2311_1_11 (ec91734_2311_1_378 P) ec91734_2311_1_189 (ec91734_2311_1_876 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2311_1_1224 P)

omit h in
theorem ec91734_2311_1_1239 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2311_1_142 (ec91734_2311_1_323 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 106119299584) ec91734_2311_1_105 (ec91734_2311_1_664 P) (Nat.add ec91734_2311_1_416 ec91734_2311_1_503) ec91734_2311_1_142 (ec91734_2311_1_323 P) (Nat.mul (nat_lit 206150144) ec91734_2311_1_178) (ec91734_2311_1_126 ec91734_2311_1_13) (ec91734_2311_1_745 P (nat_lit 206150144) (ec91734_2311_1_929 P)) (ec91734_2311_1_701 P ec91734_2311_1_13 (ec91734_2311_1_323 P) ec91734_2311_1_224 (ec91734_2311_1_869 P)) (nat_lit 127) (@Eq.refl.{1} Bool Bool.true) (ec91734_2311_1_1229 P)

omit h in
theorem ec91734_2311_1_1240 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.mul (Nat.succ (nat_lit 2)) ec91734_2311_1_768) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_962 P u ec91734_2311_1_768 Bool.false (nat_lit 2) (ec91734_2311_1_1233 P u)

omit h in
theorem ec91734_2311_1_1242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_754 P) (Nat.add ec91734_2311_1_252 ec91734_2311_1_320) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_762 P ec91734_2311_1_143 (ec91734_2311_1_396 P) ec91734_2311_1_252 ec91734_2311_1_320 (ec91734_2311_1_760 P ec91734_2311_1_77 ec91734_2311_1_232 (nat_lit 404685) (ec91734_2311_1_757 P (nat_lit 1) ec91734_2311_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16525320)) (ec91734_2311_1_943 P))) (ec91734_2311_1_758 P (ec91734_2311_1_378 P) ec91734_2311_1_305 (nat_lit 128) (ec91734_2311_1_752 P ec91734_2311_1_113 (ec91734_2311_1_378 P) ec91734_2311_1_573 (ec91734_2311_1_755 P))) (ec91734_2311_1_1234 P)

omit h in
theorem ec91734_2311_1_1243 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_754 P) (Nat.mul (Nat.succ (nat_lit 9)) ec91734_2311_1_439) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_761 P ec91734_2311_1_439 Bool.true (nat_lit 9) (ec91734_2311_1_1242 P)

omit h in
theorem ec91734_2311_1_1244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_710 P) (Nat.add ec91734_2311_1_231 ec91734_2311_1_217) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2311_1_710 P) ec91734_2311_1_142 (ec91734_2311_1_323 P) ec91734_2311_1_231 ec91734_2311_1_217 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2311_1_710 P) ec91734_2311_1_77 ec91734_2311_1_156 (nat_lit 206150144) (ec91734_2311_1_716 P (nat_lit 1) ec91734_2311_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 824600584)) (ec91734_2311_1_917 P))) (ec91734_2311_1_709 P ec91734_2311_1_15 (ec91734_2311_1_323 P) ec91734_2311_1_228 (ec91734_2311_1_871 P)) (ec91734_2311_1_1239 P)

omit h in
theorem ec91734_2311_1_1245 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_754 P) ec91734_2311_1_302 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_754 P) (Nat.add ec91734_2311_1_456 ec91734_2311_1_302) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_759 P ec91734_2311_1_456 ec91734_2311_1_302 Bool.true Bool.true (ec91734_2311_1_1243 P)

omit h in
theorem ec91734_2311_1_1246 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_710 P) ec91734_2311_1_371 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_710 P) (Nat.add ec91734_2311_1_351 ec91734_2311_1_371) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2311_1_710 P) ec91734_2311_1_351 ec91734_2311_1_371 Bool.true Bool.false (ec91734_2311_1_1244 P)

omit h in
theorem ec91734_2311_1_1248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_2311_1_44 ec91734_2311_1_75 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_583 ec91734_2311_1_548) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1086 P u (ec91734_2311_1_1087 P u)

omit h in
theorem ec91734_2311_1_1249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_583 ec91734_2311_1_548) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1248 P u ec91734_2311_1_140

omit h in
theorem ec91734_2311_1_1250 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_710 P) (Nat.add ec91734_2311_1_351 ec91734_2311_1_371) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_1246 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_2311_1_710 P) (ec91734_2311_1_356 P) (ec91734_2311_1_338 P) ec91734_2311_1_272 ec91734_2311_1_196 (ec91734_2311_1_716 P ec91734_2311_1_63 (ec91734_2311_1_356 P) (ec91734_2311_1_459 P) (ec91734_2311_1_711 P)) (ec91734_2311_1_716 P ec91734_2311_1_15 (ec91734_2311_1_323 P) ec91734_2311_1_228 (ec91734_2311_1_871 P)) (ec91734_2311_1_334 P))

omit h in
theorem ec91734_2311_1_1251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_754 P) (Nat.add ec91734_2311_1_456 ec91734_2311_1_302) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_1245 P (ec91734_2311_1_761 P ec91734_2311_1_263 Bool.true (nat_lit 3989505) (ec91734_2311_1_762 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2311_1_77 (nat_lit 0) ec91734_2311_1_213 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2311_1_754 P)) (ec91734_2311_1_950 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit h in
theorem ec91734_2311_1_1252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.mul (Nat.succ (nat_lit 58982399)) ec91734_2311_1_765) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_962 P u ec91734_2311_1_765 Bool.false (nat_lit 58982399) (ec91734_2311_1_1249 P u)

omit h in
theorem ec91734_2311_1_1254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91734_2311_1_356 P) ec91734_2311_1_150 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 824600584) ec91734_2311_1_95 (ec91734_2311_1_672 P) (Nat.add ec91734_2311_1_351 ec91734_2311_1_371) (ec91734_2311_1_356 P) ec91734_2311_1_150 (ec91734_2311_1_123 ec91734_2311_1_63) ec91734_2311_1_226 (ec91734_2311_1_709 P ec91734_2311_1_63 (ec91734_2311_1_356 P) (ec91734_2311_1_459 P) (ec91734_2311_1_711 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec91734_2311_1_710 P) ec91734_2311_1_142 ec91734_2311_1_226 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_2311_1_710 P) ec91734_2311_1_77 ec91734_2311_1_163 (nat_lit 206150144) (ec91734_2311_1_709 P (nat_lit 1) ec91734_2311_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 824600584)) (ec91734_2311_1_917 P)))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2311_1_1250 P)

omit h in
theorem ec91734_2311_1_1256 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_547 P) (Nat.add ec91734_2311_1_180 ec91734_2311_1_144) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_551 P (ec91734_2311_1_356 P) ec91734_2311_1_150 ec91734_2311_1_180 ec91734_2311_1_144 (ec91734_2311_1_544 P ec91734_2311_1_31 (ec91734_2311_1_356 P) ec91734_2311_1_188 (ec91734_2311_1_546 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2311_1_547 P) ec91734_2311_1_77 ec91734_2311_1_93 (nat_lit 206150144) (ec91734_2311_1_544 P (nat_lit 1) ec91734_2311_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 824600580)) (ec91734_2311_1_804 P))) (ec91734_2311_1_1254 P)

omit h in
theorem ec91734_2311_1_1259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_547 P) ec91734_2311_1_243 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_547 P) (Nat.add ec91734_2311_1_318 ec91734_2311_1_243) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2311_1_547 P) ec91734_2311_1_318 ec91734_2311_1_243 Bool.true Bool.true (ec91734_2311_1_1256 P)

omit h in
theorem ec91734_2311_1_1260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE ec91734_2311_1_346 ec91734_2311_1_78 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_542 ec91734_2311_1_580) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1139 P u (ec91734_2311_1_1072 P u)

omit h in
theorem ec91734_2311_1_1261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_542 ec91734_2311_1_580) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1260 P u ec91734_2311_1_244

omit h in
theorem ec91734_2311_1_1262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_547 P) (Nat.add ec91734_2311_1_318 ec91734_2311_1_243) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_1259 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2311_1_547 P) ec91734_2311_1_170 Bool.true (nat_lit 206150143) (ec91734_2311_1_551 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2311_1_77 (nat_lit 0) ec91734_2311_1_104 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2311_1_547 P)) (ec91734_2311_1_545 P (nat_lit 1) ec91734_2311_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 824600580)) (ec91734_2311_1_804 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit h in
theorem ec91734_2311_1_1263 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_2311_1_82 ec91734_2311_1_44)) (Nat.add ec91734_2311_1_552 ec91734_2311_1_550) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1126 P u (ec91734_2311_1_1089 P u)

omit h in
theorem ec91734_2311_1_1264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2311_1_362 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 824600580) ec91734_2311_1_67 (ec91734_2311_1_474 P) (Nat.add ec91734_2311_1_318 ec91734_2311_1_243) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2311_1_362 P) (nat_lit 0) ec91734_2311_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91734_2311_1_547 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec91734_2311_1_547 P) (ec91734_2311_1_356 P) ec91734_2311_1_157 (ec91734_2311_1_545 P ec91734_2311_1_31 (ec91734_2311_1_356 P) ec91734_2311_1_188 (ec91734_2311_1_546 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2311_1_1262 P)

omit h in
theorem ec91734_2311_1_1265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (ec91734_2311_1_356 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec91734_2311_1_77)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec91734_2311_1_356 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec91734_2311_1_77) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.true Bool.false (nat_lit 0) (nat_lit 64) (ec91734_2311_1_356 P) ec91734_2311_1_77 (ec91734_2311_1_1264 P)

omit h in
theorem ec91734_2311_1_1266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_809 ec91734_2311_1_823) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1129 P u (ec91734_2311_1_1093 P u)

omit h in
theorem ec91734_2311_1_1267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2311_1_430 (ec91734_2311_1_378 P) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91734_2311_1_362 P) ec91734_2311_1_125 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91734_2311_1_362 P) ec91734_2311_1_125) (ec91734_2311_1_378 P) ec91734_2311_1_430 (ec91734_2311_1_1265 P)

omit h in
theorem ec91734_2311_1_1271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_2311_1_45 ec91734_2311_1_330 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_512 ec91734_2311_1_527) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1127 P u (ec91734_2311_1_1102 P u)

omit h in
theorem ec91734_2311_1_1272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_512 ec91734_2311_1_527) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1271 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit h in
theorem ec91734_2311_1_1273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.mul (Nat.succ (nat_lit 1382399)) ec91734_2311_1_764) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_962 P u ec91734_2311_1_764 Bool.false (nat_lit 1382399) (ec91734_2311_1_1261 P u)

omit h in
theorem ec91734_2311_1_1274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) ec91734_2311_1_43 ec91734_2311_1_488 → @Eq.{1} Real ec91734_2311_1_43 ec91734_2311_1_194 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_751 ec91734_2311_1_488) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_957 P u ec91734_2311_1_194 ec91734_2311_1_43 ec91734_2311_1_751 ec91734_2311_1_488 (ec91734_2311_1_1263 P u)

omit h in
theorem ec91734_2311_1_1275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2311_1_325 P) ec91734_2311_1_138) (Nat.add ec91734_2311_1_564 ec91734_2311_1_498) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1091 P u (ec91734_2311_1_1143 P u)

omit h in
theorem ec91734_2311_1_1276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.mul (Nat.succ (nat_lit 353894399)) ec91734_2311_1_742) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_962 P u ec91734_2311_1_742 Bool.false (nat_lit 353894399) (ec91734_2311_1_1272 P u)

omit h in
theorem ec91734_2311_1_1278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) ec91734_2311_1_831 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_767 ec91734_2311_1_831) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_958 P u ec91734_2311_1_767 ec91734_2311_1_831 Bool.false Bool.false (ec91734_2311_1_1273 P u)

omit h in
theorem ec91734_2311_1_1279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_754 P) (Nat.add ec91734_2311_1_578 ec91734_2311_1_576) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_759 P ec91734_2311_1_578 ec91734_2311_1_576 Bool.true Bool.true (ec91734_2311_1_759 P ec91734_2311_1_313 ec91734_2311_1_445 Bool.false Bool.true (ec91734_2311_1_761 P ec91734_2311_1_286 Bool.false (nat_lit 1279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2311_1_754 P) ec91734_2311_1_137 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2311_1_275 (nat_lit 0) (ec91734_2311_1_757 P ec91734_2311_1_14 ec91734_2311_1_137 ec91734_2311_1_221 (ec91734_2311_1_934 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91734_2311_1_754 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec91734_2311_1_137 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec91734_2311_1_761 P ec91734_2311_1_426 Bool.true (nat_lit 8191) (ec91734_2311_1_762 P ec91734_2311_1_348 ec91734_2311_1_133 ec91734_2311_1_312 ec91734_2311_1_265 (ec91734_2311_1_760 P ec91734_2311_1_330 ec91734_2311_1_295 (nat_lit 10) (ec91734_2311_1_757 P ec91734_2311_1_47 ec91734_2311_1_330 ec91734_2311_1_366 (ec91734_2311_1_895 P))) (ec91734_2311_1_758 P ec91734_2311_1_77 ec91734_2311_1_213 (nat_lit 7) (ec91734_2311_1_950 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec91734_2311_1_65 ec91734_2311_1_465 (Nat.add ec91734_2311_1_222 ec91734_2311_1_152) ec91734_2311_1_348 ec91734_2311_1_133 (Nat.mul (nat_lit 10) ec91734_2311_1_169) (Nat.mul (nat_lit 7) ec91734_2311_1_90) (ec91734_2311_1_540 ec91734_2311_1_330 ec91734_2311_1_169 (nat_lit 10) (ec91734_2311_1_517 ec91734_2311_1_32 ec91734_2311_1_330 ec91734_2311_1_206 ec91734_2311_1_518)) (ec91734_2311_1_538 ec91734_2311_1_77 ec91734_2311_1_90 (nat_lit 7) (ec91734_2311_1_519 (nat_lit 1) ec91734_2311_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec91734_2311_1_797)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91734_2311_1_516 ec91734_2311_1_347 ec91734_2311_1_128 ec91734_2311_1_222 ec91734_2311_1_152 (ec91734_2311_1_538 ec91734_2311_1_330 ec91734_2311_1_175 (nat_lit 100) (ec91734_2311_1_519 ec91734_2311_1_32 ec91734_2311_1_330 ec91734_2311_1_206 ec91734_2311_1_518)) (ec91734_2311_1_540 ec91734_2311_1_77 ec91734_2311_1_107 (nat_lit 70) (ec91734_2311_1_517 (nat_lit 1) ec91734_2311_1_77 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec91734_2311_1_797)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec91734_2311_1_1251 P)

omit h in
theorem ec91734_2311_1_1280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_820 ec91734_2311_1_526) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2311_1_1083 P u h (ec91734_2311_1_1166 P u)

omit h in
theorem ec91734_2311_1_1281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) ec91734_2311_1_770 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_749 ec91734_2311_1_770) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_958 P u ec91734_2311_1_749 ec91734_2311_1_770 Bool.false Bool.false (ec91734_2311_1_1276 P u)

omit h in
theorem ec91734_2311_1_1283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) ec91734_2311_1_866 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_857 ec91734_2311_1_866) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2311_1_958 P u ec91734_2311_1_857 ec91734_2311_1_866 Bool.true Bool.true (ec91734_2311_1_1280 P u h)

omit h in
theorem ec91734_2311_1_1285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2311_1_430 (ec91734_2311_1_378 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16525320) ec91734_2311_1_181 (ec91734_2311_1_738 P) (Nat.add ec91734_2311_1_578 ec91734_2311_1_576) ec91734_2311_1_430 (ec91734_2311_1_378 P) (Nat.add ec91734_2311_1_249 ec91734_2311_1_304) (ec91734_2311_1_185 ec91734_2311_1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_2311_1_754 P) ec91734_2311_1_137 ec91734_2311_1_349 ec91734_2311_1_249 ec91734_2311_1_304 (ec91734_2311_1_752 P ec91734_2311_1_14 ec91734_2311_1_137 ec91734_2311_1_221 (ec91734_2311_1_934 P)) (ec91734_2311_1_758 P ec91734_2311_1_330 ec91734_2311_1_291 (nat_lit 64) (ec91734_2311_1_752 P ec91734_2311_1_47 ec91734_2311_1_330 ec91734_2311_1_366 (ec91734_2311_1_895 P)))) (ec91734_2311_1_757 P ec91734_2311_1_113 (ec91734_2311_1_378 P) ec91734_2311_1_573 (ec91734_2311_1_755 P)) (nat_lit 1279) (@Eq.refl.{1} Bool Bool.true) (ec91734_2311_1_1279 P)

omit h in
theorem ec91734_2311_1_1286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT ec91734_2311_1_132 ec91734_2311_1_347 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_497 ec91734_2311_1_536) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1157 P u (ec91734_2311_1_1125 P u)

omit h in
theorem ec91734_2311_1_1287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_497 ec91734_2311_1_536) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1286 P u OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit h in
theorem ec91734_2311_1_1292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.mul (Nat.succ (nat_lit 11750399)) ec91734_2311_1_740) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_962 P u ec91734_2311_1_740 Bool.true (nat_lit 11750399) (ec91734_2311_1_1287 P u)

omit h in
theorem ec91734_2311_1_1297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) ec91734_2311_1_773 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_746 ec91734_2311_1_773) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_958 P u ec91734_2311_1_746 ec91734_2311_1_773 Bool.true Bool.false (ec91734_2311_1_1292 P u)

omit h in
theorem ec91734_2311_1_1309 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_799 ec91734_2311_1_784) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1174 P u (ec91734_2311_1_1200 P u)

omit h in
theorem ec91734_2311_1_1310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_767 ec91734_2311_1_831) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1278 P u (ec91734_2311_1_1031 P u)

omit h in
theorem ec91734_2311_1_1312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) ec91734_2311_1_920 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_881 ec91734_2311_1_920) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_958 P u ec91734_2311_1_881 ec91734_2311_1_920 Bool.false Bool.false (ec91734_2311_1_1309 P u)

omit h in
theorem ec91734_2311_1_1313 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) ec91734_2311_1_935 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_886 ec91734_2311_1_935) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_958 P u ec91734_2311_1_886 ec91734_2311_1_935 Bool.false Bool.true (ec91734_2311_1_1310 P u)

omit h in
theorem ec91734_2311_1_1314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_789 ec91734_2311_1_798) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1220 P u (ec91734_2311_1_1173 P u)

omit h in
theorem ec91734_2311_1_1315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2311_1_342 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2311_1_325 P) ec91734_2311_1_138) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_604 ec91734_2311_1_747) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1064 P u (ec91734_2311_1_1275 P u)

omit h in
theorem ec91734_2311_1_1316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_604 ec91734_2311_1_747) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1315 P u ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91734_2311_1_325 P)).2.1 (ec91734_2311_1_35 P ec91734_2311_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1)

omit h in
theorem ec91734_2311_1_1319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.mul (Nat.succ (nat_lit 2)) ec91734_2311_1_834) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_962 P u ec91734_2311_1_834 Bool.true (nat_lit 2) (ec91734_2311_1_1316 P u)

omit h in
theorem ec91734_2311_1_1320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) ec91734_2311_1_932 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_883 ec91734_2311_1_932) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_958 P u ec91734_2311_1_883 ec91734_2311_1_932 Bool.false Bool.false (ec91734_2311_1_1314 P u)

omit h in
theorem ec91734_2311_1_1321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) (Nat.add ec91734_2311_1_864 ec91734_2311_1_875) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_1195 P (ec91734_2311_1_1214 P)

omit h in
theorem ec91734_2311_1_1323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) ec91734_2311_1_893 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_835 ec91734_2311_1_893) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_958 P u ec91734_2311_1_835 ec91734_2311_1_893 Bool.true Bool.true (ec91734_2311_1_1319 P u)

omit h in
theorem ec91734_2311_1_1324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) ec91734_2311_1_941 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) (Nat.add ec91734_2311_1_933 ec91734_2311_1_941) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_910 P ec91734_2311_1_933 ec91734_2311_1_941 Bool.true Bool.false (ec91734_2311_1_1321 P)

omit h in
theorem ec91734_2311_1_1326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_2311_1_43 ec91734_2311_1_194 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_751 ec91734_2311_1_488) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1274 P u (ec91734_2311_1_1122 P u)

omit h in
theorem ec91734_2311_1_1327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_751 ec91734_2311_1_488) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1326 P u ec91734_2311_1_240

omit h in
theorem ec91734_2311_1_1328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_811 ec91734_2311_1_890) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1132 P u (ec91734_2311_1_1266 P u)

omit h in
theorem ec91734_2311_1_1330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.mul (Nat.succ (nat_lit 58982399)) ec91734_2311_1_822) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_962 P u ec91734_2311_1_822 Bool.false (nat_lit 58982399) (ec91734_2311_1_1327 P u)

omit h in
theorem ec91734_2311_1_1332 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) ec91734_2311_1_867 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_827 ec91734_2311_1_867) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_958 P u ec91734_2311_1_827 ec91734_2311_1_867 Bool.false Bool.false (ec91734_2311_1_1330 P u)

omit h in
theorem ec91734_2311_1_1337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_970 P u) (Nat.add ec91734_2311_1_692 ec91734_2311_1_756) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1336 P u ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec91734_2311_1_403 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) Bool.false (nat_lit 20) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec91734_2311_1_317 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) Bool.false (nat_lit 20) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 20))) (@Eq.refl.{1} Bool Bool.true)).1 (ec91734_2311_1_665 P))

omit h in
theorem ec91734_2311_1_1338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_970 P u) (Nat.mul (Nat.succ (nat_lit 25599)) ec91734_2311_1_850) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_982 P u ec91734_2311_1_850 Bool.false (nat_lit 25599) (ec91734_2311_1_1337 P u)

omit h in
theorem ec91734_2311_1_1339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_970 P u) ec91734_2311_1_914 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_970 P u) (Nat.add ec91734_2311_1_852 ec91734_2311_1_914) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_975 P u ec91734_2311_1_852 ec91734_2311_1_914 Bool.false Bool.true (ec91734_2311_1_1338 P u)

omit h in
theorem ec91734_2311_1_1344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_749 ec91734_2311_1_770) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1281 P u (ec91734_2311_1_1252 P u)

omit h in
theorem ec91734_2311_1_1345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_746 ec91734_2311_1_773) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1297 P u (ec91734_2311_1_1240 P u)

omit h in
theorem ec91734_2311_1_1349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91734_2311_1_362 P) ec91734_2311_1_125 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_1267 P (ec91734_2311_1_1285 P)

omit h in
theorem ec91734_2311_1_1350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2311_1_125 (ec91734_2311_1_362 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec91734_2311_1_362 P) ec91734_2311_1_125 (ec91734_2311_1_1349 P)

omit h in
theorem ec91734_2311_1_1353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_883 ec91734_2311_1_932) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1320 P u (ec91734_2311_1_1328 P u)

omit h in
theorem ec91734_2311_1_1354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_970 P u) (Nat.add ec91734_2311_1_541 ec91734_2311_1_721) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1258 P u (ec91734_2311_1_1350 P)

omit h in
theorem ec91734_2311_1_1356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_970 P u) (Nat.mul (Nat.succ (nat_lit 582860799)) ec91734_2311_1_796) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_982 P u ec91734_2311_1_796 Bool.true (nat_lit 582860799) (ec91734_2311_1_1354 P u)

omit h in
theorem ec91734_2311_1_1357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_857 ec91734_2311_1_866) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2311_1_1283 P u h (ec91734_2311_1_1345 P u)

omit h in
theorem ec91734_2311_1_1359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) ec91734_2311_1_949 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_926 ec91734_2311_1_949) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2311_1_958 P u ec91734_2311_1_926 ec91734_2311_1_949 Bool.true Bool.false (ec91734_2311_1_1357 P u h)

omit h in
theorem ec91734_2311_1_1362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_827 ec91734_2311_1_867) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1332 P u (ec91734_2311_1_1344 P u)

omit h in
theorem ec91734_2311_1_1366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_881 ec91734_2311_1_920) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_1312 P u (ec91734_2311_1_1362 P u)

omit h in
theorem ec91734_2311_1_1367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) ec91734_2311_1_965 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_945 ec91734_2311_1_965) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2311_1_958 P u ec91734_2311_1_945 ec91734_2311_1_965 Bool.false Bool.true (ec91734_2311_1_1366 P u)

omit h in
theorem ec91734_2311_1_1368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_926 ec91734_2311_1_949) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2311_1_1359 P u h (ec91734_2311_1_1353 P u)

omit h in
theorem ec91734_2311_1_1369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) ec91734_2311_1_987 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add ec91734_2311_1_985 ec91734_2311_1_987) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2311_1_958 P u ec91734_2311_1_985 ec91734_2311_1_987 Bool.true Bool.true (ec91734_2311_1_1368 P u h)

omit h in
theorem ec91734_2311_1_1376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → Not (@LE.le.{0} Real Real.instLE (ec91734_2311_1_390 P) (ec91734_2311_1_19 P u)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec91734_2311_1_390 P) (ec91734_2311_1_19 P u))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) (Nat.add ec91734_2311_1_985 ec91734_2311_1_987) (ec91734_2311_1_1369 P u h (ec91734_2311_1_1367 P u (ec91734_2311_1_1313 P u (ec91734_2311_1_1323 P u (ec91734_2311_1_1140 P u (ec91734_2311_1_962 P u ec91734_2311_1_821 Bool.true (nat_lit 19) (ec91734_2311_1_1025 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec91734_2311_1_1375 P u) (ec91734_2311_1_390 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec91734_2311_1_390 P) (ec91734_2311_1_1375 P u) h_1) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2311_1_441 P) (ec91734_2311_1_1375 P u) (ec91734_2311_1_446 P) (ec91734_2311_1_40 P u h)))))))))) (@Eq.refl.{1} Bool Bool.true)

omit h in
theorem ec91734_2311_1_1377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real Real.instLE (ec91734_2311_1_390 P) (ec91734_2311_1_19 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec91734_2311_1_390 P) (ec91734_2311_1_19 P u)) (ec91734_2311_1_1376 P u h)

omit h in
theorem ec91734_2311_1_1378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real Real.instLE (ec91734_2311_1_19 P u) (ec91734_2311_1_365 P) → And (@LE.le.{0} Real Real.instLE (ec91734_2311_1_390 P) (ec91734_2311_1_19 P u)) (@LE.le.{0} Real Real.instLE (ec91734_2311_1_19 P u) (ec91734_2311_1_365 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ @And.intro (@LE.le.{0} Real Real.instLE (ec91734_2311_1_390 P) (ec91734_2311_1_19 P u)) (@LE.le.{0} Real Real.instLE (ec91734_2311_1_19 P u) (ec91734_2311_1_365 P)) (ec91734_2311_1_1377 P u h)

omit h in
@[reducible] noncomputable def ec91734_3117_1_116 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_108

omit h in
@[reducible] noncomputable def ec91734_3117_1_121 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_99

omit h in
@[reducible] noncomputable def ec91734_3117_1_129 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_99

omit h in
@[reducible] noncomputable def ec91734_3117_1_131 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_108

omit h in
@[reducible] noncomputable def ec91734_3117_1_139 :
    Nat :=
  ec91734_3117_1_121 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_158 :
    Nat :=
  ec91734_3117_1_131 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_162 :
    Nat :=
  ec91734_3117_1_116 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_167 :
    Nat :=
  ec91734_3117_1_129 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_172 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_145

omit h in
@[reducible] noncomputable def ec91734_3117_1_177 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_166

omit h in
@[reducible] noncomputable def ec91734_3117_1_181 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_166

omit h in
@[reducible] noncomputable def ec91734_3117_1_182 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_141

omit h in
@[reducible] noncomputable def ec91734_3117_1_187 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_141

omit h in
@[reducible] noncomputable def ec91734_3117_1_188 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_145

omit h in
@[reducible] noncomputable def ec91734_3117_1_191 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_151

omit h in
@[reducible] noncomputable def ec91734_3117_1_195 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_151

omit h in
theorem ec91734_3117_1_198 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec91734_3117_1_145) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec91734_3117_1_145 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_145 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec91734_3117_1_145

omit h in
theorem ec91734_3117_1_201 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec91734_3117_1_145) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec91734_3117_1_145 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec91734_3117_1_145 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec91734_3117_1_145 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec91734_3117_1_145 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec91734_3117_1_145

omit h in
@[reducible] noncomputable def ec91734_3117_1_204 :
    Nat :=
  ec91734_3117_1_182 (nat_lit 1)

omit h in
theorem ec91734_3117_1_205 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec91734_3117_1_145) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec91734_3117_1_145 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_145 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec91734_3117_1_145

omit h in
@[reducible] noncomputable def ec91734_3117_1_208 :
    Nat :=
  ec91734_3117_1_177 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_210 :
    Nat :=
  ec91734_3117_1_131 ec91734_3117_1_61

omit h in
@[reducible] noncomputable def ec91734_3117_1_211 :
    Nat :=
  ec91734_3117_1_187 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_212 :
    Nat :=
  ec91734_3117_1_116 ec91734_3117_1_61

omit h in
@[reducible] noncomputable def ec91734_3117_1_214 :
    Nat :=
  ec91734_3117_1_129 ec91734_3117_1_31

omit h in
theorem ec91734_3117_1_217 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec91734_3117_1_145), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 s ec91734_3117_1_145 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec91734_3117_1_145

omit h in
@[reducible] noncomputable def ec91734_3117_1_219 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_3117_1_167

omit h in
@[reducible] noncomputable def ec91734_3117_1_223 :
    Nat :=
  ec91734_3117_1_195 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_224 :
    Nat :=
  ec91734_3117_1_191 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_225 :
    Nat :=
  ec91734_3117_1_181 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_228 :
    Nat :=
  Nat.mul (nat_lit 70) ec91734_3117_1_162

omit h in
theorem ec91734_3117_1_230 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec91734_3117_1_145) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec91734_3117_1_145

omit h in
@[reducible] noncomputable def ec91734_3117_1_236 :
    Nat :=
  ec91734_3117_1_172 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_237 :
    Nat :=
  ec91734_3117_1_188 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_238 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec91734_3117_1_139

omit h in
@[reducible] noncomputable def ec91734_3117_1_245 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_233

omit h in
@[reducible] noncomputable def ec91734_3117_1_247 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_233

omit h in
@[reducible] noncomputable def ec91734_3117_1_253 :
    Nat :=
  ec91734_3117_1_188 ec91734_3117_1_49

omit h in
@[reducible] noncomputable def ec91734_3117_1_258 :
    Nat :=
  ec91734_3117_1_195 ec91734_3117_1_46

omit h in
@[reducible] noncomputable def ec91734_3117_1_259 :
    Nat :=
  ec91734_3117_1_245 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_261 :
    Nat :=
  ec91734_3117_1_182 ec91734_3117_1_45

omit h in
@[reducible] noncomputable def ec91734_3117_1_265 :
    Nat :=
  ec91734_3117_1_177 ec91734_3117_1_22

omit h in
@[reducible] noncomputable def ec91734_3117_1_273 :
    Nat :=
  ec91734_3117_1_191 ec91734_3117_1_46

omit h in
@[reducible] noncomputable def ec91734_3117_1_274 :
    Nat :=
  Nat.mul (nat_lit 3519) ec91734_3117_1_236

omit h in
@[reducible] noncomputable def ec91734_3117_1_277 :
    Nat :=
  Nat.mul (nat_lit 3519) ec91734_3117_1_237

omit h in
@[reducible] noncomputable def ec91734_3117_1_278 :
    Nat :=
  Nat.mul (nat_lit 3519) ec91734_3117_1_211

omit h in
@[reducible] noncomputable def ec91734_3117_1_279 :
    Nat :=
  Nat.mul (nat_lit 100) ec91734_3117_1_210

omit h in
@[reducible] noncomputable def ec91734_3117_1_280 :
    Nat :=
  Nat.mul (nat_lit 20493) ec91734_3117_1_223

omit h in
@[reducible] noncomputable def ec91734_3117_1_287 :
    Nat :=
  ec91734_3117_1_187 ec91734_3117_1_45

omit h in
@[reducible] noncomputable def ec91734_3117_1_292 :
    Nat :=
  ec91734_3117_1_181 ec91734_3117_1_22

omit h in
@[reducible] noncomputable def ec91734_3117_1_297 :
    Nat :=
  Nat.mul (nat_lit 69) ec91734_3117_1_208

omit h in
@[reducible] noncomputable def ec91734_3117_1_299 :
    Nat :=
  ec91734_3117_1_172 ec91734_3117_1_49

omit h in
@[reducible] noncomputable def ec91734_3117_1_302 :
    Nat :=
  ec91734_3117_1_247 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_309 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec91734_3117_1_219

omit h in
@[reducible] noncomputable def ec91734_3117_1_310 :
    Nat → Nat :=
  Nat.add ec91734_3117_1_277

omit h in
@[reducible] noncomputable def ec91734_3117_1_321 :
    Nat :=
  ec91734_3117_1_182 ec91734_3117_1_92

omit h in
@[reducible] noncomputable def ec91734_3117_1_322 :
    Nat :=
  Nat.mul (nat_lit 61479) ec91734_3117_1_302

omit h in
@[reducible] noncomputable def ec91734_3117_1_323 :
    Nat :=
  ec91734_3117_1_191 ec91734_3117_1_98

omit h in
@[reducible] noncomputable def ec91734_3117_1_326 :
    Nat :=
  ec91734_3117_1_245 ec91734_3117_1_24

omit h in
@[reducible] noncomputable def ec91734_3117_1_328 :
    Nat :=
  Nat.mul (nat_lit 100) ec91734_3117_1_292

omit h in
@[reducible] noncomputable def ec91734_3117_1_332 :
    Nat :=
  ec91734_3117_1_181 ec91734_3117_1_81

omit h in
@[reducible] noncomputable def ec91734_3117_1_333 :
    Nat :=
  ec91734_3117_1_172 ec91734_3117_1_86

omit h in
@[reducible] noncomputable def ec91734_3117_1_334 :
    Nat :=
  ec91734_3117_1_247 ec91734_3117_1_24

omit h in
@[reducible] noncomputable def ec91734_3117_1_338 :
    Nat :=
  ec91734_3117_1_177 ec91734_3117_1_81

omit h in
@[reducible] noncomputable def ec91734_3117_1_341 :
    Nat :=
  ec91734_3117_1_188 ec91734_3117_1_86

omit h in
@[reducible] noncomputable def ec91734_3117_1_343 :
    Nat :=
  Nat.mul (nat_lit 69) ec91734_3117_1_302

omit h in
@[reducible] noncomputable def ec91734_3117_1_344 :
    Nat :=
  Nat.mul (nat_lit 594) ec91734_3117_1_265

omit h in
@[reducible] noncomputable def ec91734_3117_1_345 :
    Nat :=
  Nat.mul (nat_lit 256) ec91734_3117_1_261

omit h in
@[reducible] noncomputable def ec91734_3117_1_348 :
    Nat :=
  Nat.mul (nat_lit 256) ec91734_3117_1_299

omit h in
@[reducible] noncomputable def ec91734_3117_1_349 :
    Nat :=
  Nat.mul (nat_lit 256) ec91734_3117_1_253

omit h in
@[reducible] noncomputable def ec91734_3117_1_351 :
    Nat :=
  Nat.mul (nat_lit 230) ec91734_3117_1_287

omit h in
@[reducible] noncomputable def ec91734_3117_1_353 :
    Nat :=
  ec91734_3117_1_187 ec91734_3117_1_92

omit h in
@[reducible] noncomputable def ec91734_3117_1_354 :
    Nat :=
  ec91734_3117_1_195 ec91734_3117_1_98

omit h in
theorem ec91734_3117_1_358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_3117_1_36 P) ec91734_3117_1_102)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec91734_3117_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_3117_1_36 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec91734_3117_1_36 P) ec91734_3117_1_102 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit h in
@[reducible] noncomputable def ec91734_3117_1_359 :
    Nat :=
  Nat.mul (nat_lit 12800) ec91734_3117_1_323

omit h in
@[reducible] noncomputable def ec91734_3117_1_360 :
    Nat :=
  Nat.mul (nat_lit 6) ec91734_3117_1_354

omit h in
@[reducible] noncomputable def ec91734_3117_1_363 :
    Nat :=
  ec91734_3117_1_245 ec91734_3117_1_93

omit h in
@[reducible] noncomputable def ec91734_3117_1_365 :
    Nat :=
  ec91734_3117_1_247 ec91734_3117_1_93

omit h in
@[reducible] noncomputable def ec91734_3117_1_373 :
    Nat :=
  Nat.mul (nat_lit 256) ec91734_3117_1_332

omit h in
@[reducible] noncomputable def ec91734_3117_1_378 :
    Nat :=
  Nat.mul (nat_lit 256) ec91734_3117_1_333

omit h in
@[reducible] noncomputable def ec91734_3117_1_385 :
    Nat :=
  ec91734_3117_1_245 ec91734_3117_1_134

omit h in
@[reducible] noncomputable def ec91734_3117_1_393 :
    Nat :=
  ec91734_3117_1_247 ec91734_3117_1_134

omit h in
@[reducible] noncomputable def ec91734_3117_1_396 :
    Nat :=
  Nat.mul (nat_lit 6400) ec91734_3117_1_363

omit h in
@[reducible] noncomputable def ec91734_3117_1_404 :
    Nat :=
  Nat.mul (nat_lit 6) ec91734_3117_1_393

omit h in
@[reducible] noncomputable def ec91734_3117_1_406 :
    Nat :=
  Nat.mul (nat_lit 100) ec91734_3117_1_385

omit h in
@[reducible] noncomputable def ec91734_3117_1_408 :
    Nat :=
  Nat.add ec91734_3117_1_238 ec91734_3117_1_214

omit h in
theorem ec91734_3117_1_424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@Neg.neg.{0} Real Real.instNeg (ec91734_3117_1_416 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_416 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec91734_3117_1_416 P)

omit h in
theorem ec91734_3117_1_454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91734_3117_1_436 P))) (ec91734_3117_1_436 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91734_3117_1_436 P)).2

omit h in
@[reducible] noncomputable def ec91734_3117_1_455 :
    Nat :=
  Nat.add ec91734_3117_1_341 ec91734_3117_1_299

omit h in
@[reducible] noncomputable def ec91734_3117_1_456 :
    Nat :=
  Nat.add ec91734_3117_1_297 ec91734_3117_1_328

omit h in
@[reducible] noncomputable def ec91734_3117_1_459 :
    Nat :=
  ec91734_3117_1_310 ec91734_3117_1_348

omit h in
@[reducible] noncomputable def ec91734_3117_1_460 :
    Nat :=
  Nat.add ec91734_3117_1_278 ec91734_3117_1_345

omit h in
@[reducible] noncomputable def ec91734_3117_1_462 :
    Nat :=
  Nat.add ec91734_3117_1_253 ec91734_3117_1_333

omit h in
@[reducible] noncomputable def ec91734_3117_1_473 :
    Nat :=
  ec91734_3117_1_310 ec91734_3117_1_378

omit h in
@[reducible] noncomputable def ec91734_3117_1_475 :
    Nat :=
  Nat.add ec91734_3117_1_280 ec91734_3117_1_359

omit h in
@[reducible] noncomputable def ec91734_3117_1_476 :
    Nat :=
  Nat.add ec91734_3117_1_360 ec91734_3117_1_273

omit h in
@[reducible] noncomputable def ec91734_3117_1_478 :
    Nat :=
  Nat.add ec91734_3117_1_351 ec91734_3117_1_321

omit h in
theorem ec91734_3117_1_480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec91734_3117_1_435) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec91734_3117_1_435 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

omit h in
@[reducible] noncomputable def ec91734_3117_1_483 :
    Nat :=
  ec91734_3117_1_25 ec91734_3117_1_462

omit h in
@[reducible] noncomputable def ec91734_3117_1_484 :
    Nat :=
  ec91734_3117_1_25 ec91734_3117_1_455

omit h in
@[reducible] noncomputable def ec91734_3117_1_485 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 229)) ec91734_3117_1_460

omit h in
@[reducible] noncomputable def ec91734_3117_1_486 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec91734_3117_1_456

omit h in
@[reducible] noncomputable def ec91734_3117_1_488 :
    Nat :=
  Nat.add ec91734_3117_1_344 ec91734_3117_1_373

omit h in
@[reducible] noncomputable def ec91734_3117_1_493 :
    Nat :=
  ec91734_3117_1_25 ec91734_3117_1_478

omit h in
theorem ec91734_3117_1_494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec91734_3117_1_402 (ec91734_3117_1_105 P)) (ec91734_3117_1_105 P) Bool.false (nat_lit 8) (nat_lit 1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec91734_3117_1_402 (ec91734_3117_1_105 P) Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 8))

omit h in
@[reducible] noncomputable def ec91734_3117_1_496 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec91734_3117_1_475

omit h in
@[reducible] noncomputable def ec91734_3117_1_497 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec91734_3117_1_476

omit h in
@[reducible] noncomputable def ec91734_3117_1_498 :
    Nat :=
  Nat.add ec91734_3117_1_322 ec91734_3117_1_396

omit h in
@[reducible] noncomputable def ec91734_3117_1_506 :
    Nat :=
  ec91734_3117_1_6 ec91734_3117_1_488

omit h in
@[reducible] noncomputable def ec91734_3117_1_507 :
    Nat :=
  Nat.add ec91734_3117_1_343 ec91734_3117_1_406

omit h in
theorem ec91734_3117_1_511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec91734_3117_1_501 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_3117_1_501 P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_3117_1_501 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec91734_3117_1_501 P))) (And (@LT.lt.{0} Real Real.instLT (ec91734_3117_1_501 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec91734_3117_1_501 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_3117_1_501 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec91734_3117_1_501 P))) (@LE.le.{0} Real Real.instLE (ec91734_3117_1_501 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec91734_3117_1_501 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec91734_3117_1_501 P)

omit h in
theorem ec91734_3117_1_513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_3117_1_501 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec91734_3117_1_501 P))) (And (@LT.lt.{0} Real Real.instLT (ec91734_3117_1_501 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec91734_3117_1_501 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_3117_1_501 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec91734_3117_1_501 P))) (@LE.le.{0} Real Real.instLE (ec91734_3117_1_501 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec91734_3117_1_501 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91734_3117_1_511 P).2

omit h in
@[reducible] noncomputable def ec91734_3117_1_518 :
    Nat :=
  ec91734_3117_1_6 ec91734_3117_1_498

omit h in
theorem ec91734_3117_1_521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_3117_1_416 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_3117_1_416 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91734_3117_1_416 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec91734_3117_1_36 P) ec91734_3117_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 115))).1

omit h in
@[reducible] noncomputable def ec91734_3117_1_523 :
    Nat :=
  Nat.add ec91734_3117_1_404 ec91734_3117_1_365

omit h in
@[reducible] noncomputable def ec91734_3117_1_532 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec91734_3117_1_507

omit h in
theorem ec91734_3117_1_554 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec91734_3117_1_151 ec91734_3117_1_503 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec91734_3117_1_151 ec91734_3117_1_503) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_151 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec91734_3117_1_151 ec91734_3117_1_503

omit h in
theorem ec91734_3117_1_555 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec91734_3117_1_151 ec91734_3117_1_503 ec91734_3117_1_151 ec91734_3117_1_503 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec91734_3117_1_151 ec91734_3117_1_503

omit h in
theorem ec91734_3117_1_557 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec91734_3117_1_151 ec91734_3117_1_503 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec91734_3117_1_151 ec91734_3117_1_503 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec91734_3117_1_151 ec91734_3117_1_503

omit h in
theorem ec91734_3117_1_558 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec91734_3117_1_151 ec91734_3117_1_503 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec91734_3117_1_151 ec91734_3117_1_503) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_151 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec91734_3117_1_151 ec91734_3117_1_503

omit h in
theorem ec91734_3117_1_559 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_552 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_552 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_3117_1_552

omit h in
theorem ec91734_3117_1_561 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_3117_1_552 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_3117_1_552 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91734_3117_1_552

omit h in
theorem ec91734_3117_1_562 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_552 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_552 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91734_3117_1_552

omit h in
theorem ec91734_3117_1_572 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec91734_3117_1_108 ec91734_3117_1_538 ec91734_3117_1_108 ec91734_3117_1_538 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec91734_3117_1_108 ec91734_3117_1_538

omit h in
theorem ec91734_3117_1_574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 (ec91734_3117_1_526 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec91734_3117_1_145 (ec91734_3117_1_526 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_145 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_198 (ec91734_3117_1_526 P)

omit h in
theorem ec91734_3117_1_575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 (ec91734_3117_1_526 P) ec91734_3117_1_145 (ec91734_3117_1_526 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_217 (ec91734_3117_1_526 P)

omit h in
theorem ec91734_3117_1_576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 (ec91734_3117_1_526 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 (ec91734_3117_1_526 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_230 (ec91734_3117_1_526 P)

omit h in
theorem ec91734_3117_1_579 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec91734_3117_1_108 ec91734_3117_1_538 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec91734_3117_1_108 ec91734_3117_1_538) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_108 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec91734_3117_1_108 ec91734_3117_1_538

omit h in
theorem ec91734_3117_1_580 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec91734_3117_1_108 ec91734_3117_1_538 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec91734_3117_1_108 ec91734_3117_1_538) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_108 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec91734_3117_1_108 ec91734_3117_1_538

omit h in
theorem ec91734_3117_1_581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 (ec91734_3117_1_526 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec91734_3117_1_145 (ec91734_3117_1_526 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_145 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_205 (ec91734_3117_1_526 P)

omit h in
theorem ec91734_3117_1_584 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_582 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_582 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91734_3117_1_582

omit h in
theorem ec91734_3117_1_585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_578 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_578 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_3117_1_578 P)

omit h in
theorem ec91734_3117_1_586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_578 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_578 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_3117_1_578 P)

omit h in
theorem ec91734_3117_1_587 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_582 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_582 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_3117_1_582

omit h in
theorem ec91734_3117_1_597 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_3117_1_99 ec91734_3117_1_560 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec91734_3117_1_99 ec91734_3117_1_560) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_99 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec91734_3117_1_99 ec91734_3117_1_560

omit h in
theorem ec91734_3117_1_598 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_3117_1_99 ec91734_3117_1_560 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec91734_3117_1_99 ec91734_3117_1_560) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_99 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec91734_3117_1_99 ec91734_3117_1_560

omit h in
theorem ec91734_3117_1_599 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_3117_1_99 ec91734_3117_1_560 ec91734_3117_1_99 ec91734_3117_1_560 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec91734_3117_1_99 ec91734_3117_1_560

omit h in
@[reducible] noncomputable def ec91734_3117_1_604 :
    Nat :=
  Nat.add ec91734_3117_1_523 ec91734_3117_1_326

omit h in
@[reducible] noncomputable def ec91734_3117_1_609 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec91734_3117_1_604

omit h in
theorem ec91734_3117_1_612 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec91734_3117_1_79 (ec91734_3117_1_590 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec91734_3117_1_79 (ec91734_3117_1_590 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_79 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 36) ec91734_3117_1_79 (ec91734_3117_1_590 P)

omit h in
theorem ec91734_3117_1_615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec91734_3117_1_79 (ec91734_3117_1_590 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec91734_3117_1_79 (ec91734_3117_1_590 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_79 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 36) ec91734_3117_1_79 (ec91734_3117_1_590 P)

omit h in
theorem ec91734_3117_1_616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec91734_3117_1_79 (ec91734_3117_1_590 P) ec91734_3117_1_79 (ec91734_3117_1_590 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 36) ec91734_3117_1_79 (ec91734_3117_1_590 P)

omit h in
theorem ec91734_3117_1_617 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_614 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_3117_1_614 P)

omit h in
theorem ec91734_3117_1_622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_614 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91734_3117_1_614 P)

omit h in
theorem ec91734_3117_1_627 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec91734_3117_1_233 ec91734_3117_1_583 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec91734_3117_1_233 ec91734_3117_1_583 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec91734_3117_1_233 ec91734_3117_1_583

omit h in
theorem ec91734_3117_1_628 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec91734_3117_1_233 ec91734_3117_1_583 ec91734_3117_1_233 ec91734_3117_1_583 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec91734_3117_1_233 ec91734_3117_1_583

omit h in
@[reducible] noncomputable def ec91734_3117_1_635 :
    Nat :=
  Nat.add ec91734_3117_1_473 ec91734_3117_1_484

omit h in
theorem ec91734_3117_1_642 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec91734_3117_1_166 ec91734_3117_1_600 ec91734_3117_1_166 ec91734_3117_1_600 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec91734_3117_1_166 ec91734_3117_1_600

omit h in
theorem ec91734_3117_1_649 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec91734_3117_1_166 ec91734_3117_1_600 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec91734_3117_1_166 ec91734_3117_1_600 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec91734_3117_1_166 ec91734_3117_1_600

omit h in
theorem ec91734_3117_1_660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3474024) ec91734_3117_1_141 (ec91734_3117_1_606 P) ec91734_3117_1_141 (ec91734_3117_1_606 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3474024) ec91734_3117_1_141 (ec91734_3117_1_606 P)

omit h in
theorem ec91734_3117_1_662 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3474024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3474024) ec91734_3117_1_141 (ec91734_3117_1_606 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3474024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3474024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3474024) ec91734_3117_1_141 (ec91734_3117_1_606 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3474024) ec91734_3117_1_141 (ec91734_3117_1_606 P)

omit h in
theorem ec91734_3117_1_682 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 ec91734_3117_1_621 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 ec91734_3117_1_621 d t :=
  ec91734_3117_1_230 ec91734_3117_1_621

omit h in
theorem ec91734_3117_1_690 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 ec91734_3117_1_621 ec91734_3117_1_145 ec91734_3117_1_621 :=
  ec91734_3117_1_217 ec91734_3117_1_621

omit h in
@[reducible] noncomputable def ec91734_3117_1_781 :
    Nat :=
  Nat.add ec91734_3117_1_518 ec91734_3117_1_609

omit h in
theorem ec91734_3117_1_823 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec91734_3117_1_151 ec91734_3117_1_503 ec91734_3117_1_98 ec91734_3117_1_414 :=
  ec91734_3117_1_557 ec91734_3117_1_98 ec91734_3117_1_76 ec91734_3117_1_414 ec91734_3117_1_555

omit h in
theorem ec91734_3117_1_841 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec91734_3117_1_108 ec91734_3117_1_538 ec91734_3117_1_61 ec91734_3117_1_293 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec91734_3117_1_108 ec91734_3117_1_538 ec91734_3117_1_61 ec91734_3117_1_430 ec91734_3117_1_293 ec91734_3117_1_572

omit h in
theorem ec91734_3117_1_855 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_3117_1_99 ec91734_3117_1_560 ec91734_3117_1_31 ec91734_3117_1_298 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec91734_3117_1_99 ec91734_3117_1_560 ec91734_3117_1_31 ec91734_3117_1_466 ec91734_3117_1_298 ec91734_3117_1_599

omit h in
theorem ec91734_3117_1_881 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec91734_3117_1_233 ec91734_3117_1_583 ec91734_3117_1_134 ec91734_3117_1_502 :=
  ec91734_3117_1_627 ec91734_3117_1_134 ec91734_3117_1_73 ec91734_3117_1_502 ec91734_3117_1_628

omit h in
theorem ec91734_3117_1_899 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec91734_3117_1_166 ec91734_3117_1_600 ec91734_3117_1_81 ec91734_3117_1_537 :=
  ec91734_3117_1_649 ec91734_3117_1_81 ec91734_3117_1_76 ec91734_3117_1_537 ec91734_3117_1_642

omit h in
theorem ec91734_3117_1_909 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec91734_3117_1_151 ec91734_3117_1_503 ec91734_3117_1_46 ec91734_3117_1_288 :=
  ec91734_3117_1_557 ec91734_3117_1_46 ec91734_3117_1_63 ec91734_3117_1_288 ec91734_3117_1_823

omit h in
theorem ec91734_3117_1_924 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 ec91734_3117_1_621 ec91734_3117_1_86 ec91734_3117_1_413 :=
  ec91734_3117_1_682 ec91734_3117_1_86 ec91734_3117_1_471 ec91734_3117_1_413 ec91734_3117_1_690

omit h in
theorem ec91734_3117_1_963 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec91734_3117_1_233 ec91734_3117_1_583 ec91734_3117_1_93 ec91734_3117_1_412 :=
  ec91734_3117_1_627 ec91734_3117_1_93 ec91734_3117_1_63 ec91734_3117_1_412 ec91734_3117_1_881

omit h in
theorem ec91734_3117_1_970 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec91734_3117_1_166 ec91734_3117_1_600 ec91734_3117_1_22 ec91734_3117_1_301 :=
  ec91734_3117_1_649 ec91734_3117_1_22 ec91734_3117_1_430 ec91734_3117_1_301 ec91734_3117_1_899

omit h in
theorem ec91734_3117_1_973 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 ec91734_3117_1_621 ec91734_3117_1_49 ec91734_3117_1_286 :=
  ec91734_3117_1_682 ec91734_3117_1_49 ec91734_3117_1_66 ec91734_3117_1_286 ec91734_3117_1_924

omit h in
theorem ec91734_3117_1_990 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec91734_3117_1_233 ec91734_3117_1_583 ec91734_3117_1_24 ec91734_3117_1_266 :=
  ec91734_3117_1_627 ec91734_3117_1_24 ec91734_3117_1_66 ec91734_3117_1_266 ec91734_3117_1_963

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


