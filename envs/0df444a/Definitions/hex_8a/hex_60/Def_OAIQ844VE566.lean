-- Prove2me | Definitions.hex_8a.hex_60.Def_OAIQ844VE566
-- name    : OAIQ844VE566
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T07:18:12.584488+00:00
-- url     : https://prove2.me/theorems/8a602dbf-03be-5831-92f9-86e2b381fa9b
-- title:
--   Definitions bundle OAIQ844VE566 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 444 declarations of OpenAI's Lean: 92 definitions and 352 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2642_1_74`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_163`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_168`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_169`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_173`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_178`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_179`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_184`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_186`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_197`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_202`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_203`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_206`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_215`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_216`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_218`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_221`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_226`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_231`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_235`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_239`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_240`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_242`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_248`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_249`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_252`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_256`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_260`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_262`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_267`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_269`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_272`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_275`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_283`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_285`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_291`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_3117_1_294` and 52 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_TransportPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportPath.lean), [`EffectiveVojta_Obstruction_TransportSchedule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportSchedule.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE555`, `OAIQ844VE557`, `OAIQ844VE558`, `OAIQ844VE559` and `OAIQ844VE560` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE572`, `OAIQ844VE573` and `OAIQ844VE574`.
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
import Definitions.hex_a2.hex_dd.Def_OAIQ844VE555
import Definitions.hex_d1.hex_3c.Def_OAIQ844VE557
import Definitions.hex_cd.hex_cb.Def_OAIQ844VE558
import Definitions.hex_25.hex_d7.Def_OAIQ844VE559
import Definitions.hex_a2.hex_cc.Def_OAIQ844VE560

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
theorem ec85815_5526_1_2812 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_529 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 ec85815_5526_1_273) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2031 P C i ec85815_5526_1_273 (ec85815_5526_1_529 P) (ec85815_5526_1_1161 P) (ec85815_5526_1_2790 P C i)

omit hf hc in
theorem ec85815_5526_1_2813 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (ec85815_5526_1_529 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 ec85815_5526_1_273) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i ec85815_5526_1_273 (ec85815_5526_1_529 P) (ec85815_5526_1_1161 P) (ec85815_5526_1_2790 P C i)

omit hf hc in
theorem ec85815_5526_1_2833 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5526_1_529 P))) (Nat.mul (nat_lit 65536) ec85815_5526_1_1083) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2033 P C i (ec85815_5526_1_529 P) ec85815_5526_1_1083 (nat_lit 65536) (ec85815_5526_1_2812 P C i)

omit hf hc in
theorem ec85815_5526_1_2862 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (ec85815_5526_1_617 P) ec85815_5526_1_1421 → @LT.lt.{0} Real Real.instLT (ec85815_5526_1_561 P) (ec85815_5526_1_617 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1105 ec85815_5526_1_1421) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2037 P C i (ec85815_5526_1_561 P) (ec85815_5526_1_617 P) ec85815_5526_1_1105 ec85815_5526_1_1421 (ec85815_5526_1_2833 P C i)

omit hf hc in
theorem ec85815_5526_1_3147 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5526_1_529 P) (ec85815_5526_1_166 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1121 ec85815_5526_1_1087) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2834 P C i (ec85815_5526_1_2813 P C i)

omit hf hc in
theorem ec85815_5526_1_3148 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1121 ec85815_5526_1_1087) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3147 P C i (ec85815_5526_1_431 P)

omit hf hc in
theorem ec85815_5526_1_3159 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.mul (Nat.succ (nat_lit 3801087)) ec85815_5526_1_1479) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2035 P C i ec85815_5526_1_1479 Bool.false (nat_lit 3801087) (ec85815_5526_1_3148 P C i)

omit hf hc in
theorem ec85815_5526_1_3162 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) ec85815_5526_1_1551 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1496 ec85815_5526_1_1551) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2039 P C i ec85815_5526_1_1496 ec85815_5526_1_1551 Bool.false Bool.false (ec85815_5526_1_3159 P C i)

omit hf hc in
theorem ec85815_5526_1_3336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1496 ec85815_5526_1_1551) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3162 P C i (ec85815_5526_1_3028 P C i)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportSchedule
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec91734_1896_1_287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add ec91734_1896_1_127 ec91734_1896_1_144) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_1896_1_280 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91734_1896_1_81 P) u (ec91734_1896_1_133 P u h) (ec91734_1896_1_172 P))

omit h in
theorem ec91734_1896_1_294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.mul (Nat.succ (nat_lit 63)) ec91734_1896_1_178) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_1896_1_230 P u ec91734_1896_1_178 Bool.false (nat_lit 63) (ec91734_1896_1_287 P u h)

omit h in
theorem ec91734_1896_1_306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) ec91734_1896_1_197 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add ec91734_1896_1_181 ec91734_1896_1_197) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_1896_1_232 P u ec91734_1896_1_181 ec91734_1896_1_197 Bool.false Bool.false (ec91734_1896_1_294 P u h)

omit h in
theorem ec91734_1896_1_373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_1896_1_13 ec91734_1896_1_50 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add ec91734_1896_1_103 ec91734_1896_1_93) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_321 P u (ec91734_1896_1_324 P u)

omit h in
theorem ec91734_1896_1_374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add ec91734_1896_1_103 ec91734_1896_1_93) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_373 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit h in
theorem ec91734_1896_1_377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.mul (Nat.succ (nat_lit 72575719832063)) ec91734_1896_1_148) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_230 P u ec91734_1896_1_148 Bool.false (nat_lit 72575719832063) (ec91734_1896_1_374 P u)

omit h in
theorem ec91734_1896_1_380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) ec91734_1896_1_198 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add ec91734_1896_1_151 ec91734_1896_1_198) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_232 P u ec91734_1896_1_151 ec91734_1896_1_198 Bool.false Bool.false (ec91734_1896_1_377 P u)

omit h in
theorem ec91734_1896_1_392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add ec91734_1896_1_181 ec91734_1896_1_197) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_1896_1_306 P u h (ec91734_1896_1_365 P u)

omit h in
theorem ec91734_1896_1_398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add ec91734_1896_1_160 ec91734_1896_1_163) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_367 P u (ec91734_1896_1_359 P u)

omit h in
theorem ec91734_1896_1_400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add ec91734_1896_1_174 ec91734_1896_1_208) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_1896_1_348 P u (ec91734_1896_1_392 P u h)

omit h in
theorem ec91734_1896_1_405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add ec91734_1896_1_153 ec91734_1896_1_199) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_385 P u (ec91734_1896_1_398 P u)

omit h in
theorem ec91734_1896_1_406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add ec91734_1896_1_151 ec91734_1896_1_198) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_380 P u (ec91734_1896_1_401 P u)

omit h in
theorem ec91734_1896_1_408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add ec91734_1896_1_207 ec91734_1896_1_205) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_394 P u (ec91734_1896_1_406 P u)

omit h in
theorem ec91734_1896_1_409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) ec91734_1896_1_237 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add ec91734_1896_1_219 ec91734_1896_1_237) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1896_1_232 P u ec91734_1896_1_219 ec91734_1896_1_237 Bool.false Bool.true (ec91734_1896_1_408 P u)

omit h in
theorem ec91734_1896_1_410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add ec91734_1896_1_212 ec91734_1896_1_214) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_1896_1_404 P u (ec91734_1896_1_400 P u h)

omit h in
theorem ec91734_1896_1_411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add ec91734_1896_1_219 ec91734_1896_1_237) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_1896_1_409 P u (ec91734_1896_1_410 P u h)

omit h in
theorem ec91734_1896_1_413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → Not (@LE.le.{0} Real Real.instLE (ec91734_1896_1_54 P) u) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec91734_1896_1_54 P) u)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2451670820708948) ec91734_1896_1_83 (ec91734_1896_1_223 P u) (Nat.add ec91734_1896_1_238 ec91734_1896_1_240) (ec91734_1896_1_412 P u ec91734_1896_1_238 ec91734_1896_1_240 Bool.true Bool.true (ec91734_1896_1_412 P u ec91734_1896_1_216 ec91734_1896_1_221 Bool.true Bool.false (ec91734_1896_1_412 P u ec91734_1896_1_196 ec91734_1896_1_206 Bool.true Bool.true (ec91734_1896_1_412 P u ec91734_1896_1_186 ec91734_1896_1_101 Bool.true Bool.true (ec91734_1896_1_230 P u ec91734_1896_1_184 Bool.true (nat_lit 63) (ec91734_1896_1_264 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false u (ec91734_1896_1_54 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec91734_1896_1_54 P) u h_1) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_1896_1_81 P) u (ec91734_1896_1_172 P) (ec91734_1896_1_133 P u h))))) (ec91734_1896_1_339 P u)) (ec91734_1896_1_405 P u)) (ec91734_1896_1_407 P u)) (ec91734_1896_1_411 P u h)) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma large : (P.s : ℝ)^4 ≤ u := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec91734_1896_1_54 P) u) (ec91734_1896_1_413 P u h))

omit h in
theorem ec91734_2311_1_42 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) u :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.pos P u h

omit h in
theorem ec91734_2311_1_1237 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_970 P u) (Nat.add ec91734_2311_1_639 ec91734_2311_1_683) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2311_1_1235 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false u (ec91734_2311_1_483 P) (ec91734_2311_1_687 P u h) (ec91734_2311_1_42 P u h))

omit h in
theorem ec91734_2311_1_1241 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_970 P u) (Nat.mul (Nat.succ (nat_lit 25599)) ec91734_2311_1_807) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2311_1_982 P u ec91734_2311_1_807 Bool.false (nat_lit 25599) (ec91734_2311_1_1237 P u h)

omit h in
theorem ec91734_2311_1_1257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_970 P u) (Nat.add ec91734_2311_1_684 ec91734_2311_1_832) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2311_1_1255 P u ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec91734_2311_1_403 P) (ec91734_2311_1_53 P)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero u (ec91734_2311_1_483 P) (ec91734_2311_1_42 P u h) (ec91734_2311_1_687 P u h)))

omit h in
theorem ec91734_2311_1_1270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_970 P u) (Nat.mul (Nat.succ (nat_lit 25599)) ec91734_2311_1_872) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2311_1_982 P u ec91734_2311_1_872 Bool.false (nat_lit 25599) (ec91734_2311_1_1257 P u h)

omit h in
theorem ec91734_2311_1_1331 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_970 P u) (Nat.add ec91734_2311_1_587 ec91734_2311_1_800) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2311_1_1329 P u ((ec91734_2311_1_136 P u).2.2.2.2.2.2.2.2.2.2.1 ((ec91734_2311_1_136 P u).1 (ec91734_2311_1_42 P u h) ((ec91734_2311_1_38 P).2.1 (ec91734_2311_1_665 P))))

omit h in
theorem ec91734_2311_1_1333 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_970 P u) (Nat.mul (Nat.succ (nat_lit 25599)) ec91734_2311_1_858) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2311_1_982 P u ec91734_2311_1_858 Bool.false (nat_lit 25599) (ec91734_2311_1_1331 P u h)

omit h in
theorem ec91734_2311_1_1334 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_970 P u) ec91734_2311_1_801 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_970 P u) (Nat.add ec91734_2311_1_860 ec91734_2311_1_801) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2311_1_975 P u ec91734_2311_1_860 ec91734_2311_1_801 Bool.false Bool.true (ec91734_2311_1_1333 P u h)

omit h in
theorem ec91734_2311_1_1348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_970 P u) (Nat.add ec91734_2311_1_783 ec91734_2311_1_816) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2311_1_1303 P u (ec91734_2311_1_1241 P u h)

omit h in
theorem ec91734_2311_1_1360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_970 P u) (Nat.add ec91734_2311_1_788 ec91734_2311_1_887) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2311_1_1308 P u (ec91734_2311_1_1348 P u h)

omit h in
theorem ec91734_2311_1_1365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_970 P u) (Nat.add ec91734_2311_1_860 ec91734_2311_1_801) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2311_1_1334 P u h (ec91734_2311_1_1356 P u)

omit h in
theorem ec91734_2311_1_1370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_970 P u) (Nat.add ec91734_2311_1_852 ec91734_2311_1_914) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2311_1_1339 P u (ec91734_2311_1_1365 P u h)

omit h in
theorem ec91734_2311_1_1371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_970 P u) (Nat.add ec91734_2311_1_897 ec91734_2311_1_923) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2311_1_1358 P u (ec91734_2311_1_1360 P u h)

omit h in
theorem ec91734_2311_1_1372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_970 P u) ec91734_2311_1_984 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_970 P u) (Nat.add ec91734_2311_1_951 ec91734_2311_1_984) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2311_1_975 P u ec91734_2311_1_951 ec91734_2311_1_984 Bool.false Bool.true (ec91734_2311_1_1371 P u h)

omit h in
theorem ec91734_2311_1_1381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → Not (@LE.le.{0} Real Real.instLE (ec91734_2311_1_502 P u) (ec91734_2311_1_365 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec91734_2311_1_502 P u) (ec91734_2311_1_365 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P) (Nat.add ec91734_2311_1_933 ec91734_2311_1_941) (ec91734_2311_1_1324 P (ec91734_2311_1_1176 P (ec91734_2311_1_1044 P (ec91734_2311_1_1023 P (ec91734_2311_1_912 P ec91734_2311_1_769 Bool.false (nat_lit 639) (ec91734_2311_1_1056 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 15) (ec91734_2311_1_324 P) (ec91734_2311_1_323 P) ((ec91734_2311_1_282 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2311_1_54 P) (ec91734_2311_1_2 P) (ec91734_2311_1_989 P) (ec91734_2311_1_16 P))) (ec91734_2311_1_1291 P u (ec91734_2311_1_1374 P u (ec91734_2311_1_1372 P u h (ec91734_2311_1_1379 P u ec91734_2311_1_925 ec91734_2311_1_939 Bool.true Bool.true (ec91734_2311_1_1379 P u ec91734_2311_1_841 ec91734_2311_1_873 Bool.true Bool.false (ec91734_2311_1_982 P u ec91734_2311_1_838 Bool.true (nat_lit 255999999) (ec91734_2311_1_1049 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec91734_2311_1_365 P) (ec91734_2311_1_1380 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec91734_2311_1_1380 P u) (ec91734_2311_1_365 P) h_1) (ec91734_2311_1_360 P).1))) (ec91734_2311_1_1270 P u h)) (ec91734_2311_1_1370 P u h)))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit h in
theorem ec91734_2311_1_1382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real Real.instLE (ec91734_2311_1_502 P u) (ec91734_2311_1_365 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec91734_2311_1_502 P u) (ec91734_2311_1_365 P)) (ec91734_2311_1_1381 P u h)

omit h in
theorem ec91734_2311_1_1383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real Real.instLE (ec91734_2311_1_19 P u) (ec91734_2311_1_365 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ (by have ec_h := (ec91734_2311_1_1382 P u h); (try unfold HDiv.hDiv instHDiv DivInvMonoid.toDiv Real.instDivInvMonoid Real.log OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H instOfNatAtLeastTwo Real.instNatCast at ec_h); exact ec_h)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma admissible : InterpolationScale P (costBound P u) := by
  exact (ec91734_2311_1_1378 P u h (ec91734_2311_1_1383 P u h))

omit h in
theorem ec91734_2642_1_20 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91734_2642_1_18 P).2

omit h in
@[reducible] noncomputable def ec91734_2642_1_74 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_2642_1_53

omit h in
theorem ec91734_2642_1_544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_275 ec91734_2642_1_263) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_536 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec91734_2642_1_117 (ec91734_2642_1_34 P) (ec91734_2642_1_130 P) ec91734_2642_1_411)

omit h in
theorem ec91734_2642_1_553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 619312808753561599)) ec91734_2642_1_344) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_431 P u ec91734_2642_1_344 Bool.false (nat_lit 619312808753561599) (ec91734_2642_1_544 P u)

omit h in
theorem ec91734_2642_1_555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (ec91734_2642_1_26 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2642_1_201 ec91734_2642_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_424 P u ec91734_2642_1_99 (ec91734_2642_1_26 P) (ec91734_2642_1_359 P) (ec91734_2642_1_552 P u)

omit h in
theorem ec91734_2642_1_559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) ec91734_2642_1_305 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_346 ec91734_2642_1_305) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_432 P u ec91734_2642_1_346 ec91734_2642_1_305 Bool.false Bool.false (ec91734_2642_1_553 P u)

omit h in
theorem ec91734_2642_1_577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_146 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2642_1_201 ec91734_2642_1_82) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_423 P u ec91734_2642_1_82 (ec91734_2642_1_146 P) (ec91734_2642_1_245 P) (ec91734_2642_1_570 P u)

omit h in
theorem ec91734_2642_1_583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (ec91734_2642_1_26 P) ec91734_2642_1_234 → @LE.le.{0} Real Real.instLE (ec91734_2642_1_146 P) (ec91734_2642_1_26 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_223 ec91734_2642_1_234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_429 P u (ec91734_2642_1_146 P) (ec91734_2642_1_26 P) ec91734_2642_1_223 ec91734_2642_1_234 (ec91734_2642_1_577 P u)

omit h in
theorem ec91734_2642_1_683 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_2642_1_146 P) (ec91734_2642_1_26 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_223 ec91734_2642_1_234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_583 P u (ec91734_2642_1_555 P u)

omit h in
theorem ec91734_2642_1_684 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_223 ec91734_2642_1_234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_683 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91734_2642_1_137 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec91734_2642_1_20 P) (ec91734_2642_1_142 P))

omit h in
theorem ec91734_2642_1_686 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 1638399)) ec91734_2642_1_304) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_431 P u ec91734_2642_1_304 Bool.false (nat_lit 1638399) (ec91734_2642_1_684 P u)

omit h in
theorem ec91734_2642_1_716 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_346 ec91734_2642_1_305) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_559 P u (ec91734_2642_1_686 P u)

omit h in
theorem ec91734_2642_1_731 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_385 ec91734_2642_1_379) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_657 P u (ec91734_2642_1_716 P u)

omit h in
theorem ec91734_2864_1_67 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LE.le.{0} Real Real.instLE (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 20) (@instOfNatAtLeastTwo.{0} Real (nat_lit 20) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 19) (instOfNatNat (nat_lit 19))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 18) (instOfNatNat (nat_lit 18))))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.costBound P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.le_costBound P u h

omit h in
theorem ec91734_2864_1_1330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_1 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_915 P) (ec91734_2864_1_1 P u) (ec91734_2864_1_920 P) (ec91734_2864_1_67 P u h)

omit h in
theorem ec91734_2864_1_2053 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_938 ec91734_2864_1_1148) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_2047 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91734_2864_1_1 P u) (ec91734_2864_1_727 P) (@And.right (@LE.le.{0} Real Real.instLE (Real.exp (ec91734_2864_1_561 P (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast ((by have ec_h := (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance); (try unfold HAdd.hAdd instHAdd instAddNat OfNat.ofNat instOfNatNat at ec_h); exact ec_h)))))) (ec91734_2864_1_1 P u)) (@LE.le.{0} Real Real.instLE (ec91734_2864_1_1 P u) (ec91734_2864_1_727 P)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.admissible P u h)) (ec91734_2864_1_1330 P u h))

omit h in
theorem ec91734_2864_1_2069 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.mul (Nat.succ (nat_lit 199)) ec91734_2864_1_1388) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1768 P u ec91734_2864_1_1388 Bool.false (nat_lit 199) (ec91734_2864_1_2053 P u h)

omit h in
theorem ec91734_2864_1_2080 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) ec91734_2864_1_1536 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1402 ec91734_2864_1_1536) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2864_1_1767 P u ec91734_2864_1_1402 ec91734_2864_1_1536 Bool.false Bool.true (ec91734_2864_1_2069 P u h)

omit h in
@[reducible] noncomputable def ec91734_3117_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_91

omit h in
@[reducible] noncomputable def ec91734_3117_1_133 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_91

omit h in
@[reducible] noncomputable def ec91734_3117_1_148 :
    Nat :=
  ec91734_3117_1_122 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_163 :
    Nat :=
  ec91734_3117_1_126 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_168 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_165

omit h in
@[reducible] noncomputable def ec91734_3117_1_169 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_165

omit h in
@[reducible] noncomputable def ec91734_3117_1_173 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_149

omit h in
@[reducible] noncomputable def ec91734_3117_1_178 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_142

omit h in
@[reducible] noncomputable def ec91734_3117_1_179 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_155

omit h in
@[reducible] noncomputable def ec91734_3117_1_184 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_155

omit h in
@[reducible] noncomputable def ec91734_3117_1_186 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_142

omit h in
@[reducible] noncomputable def ec91734_3117_1_197 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_149

omit h in
@[reducible] noncomputable def ec91734_3117_1_202 :
    Nat :=
  ec91734_3117_1_126 ec91734_3117_1_19

omit h in
@[reducible] noncomputable def ec91734_3117_1_203 :
    Nat :=
  ec91734_3117_1_184 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_206 :
    Nat :=
  ec91734_3117_1_186 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_215 :
    Nat :=
  ec91734_3117_1_179 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_216 :
    Nat :=
  ec91734_3117_1_128 ec91734_3117_1_13

omit h in
@[reducible] noncomputable def ec91734_3117_1_218 :
    Nat :=
  ec91734_3117_1_169 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_221 :
    Nat :=
  ec91734_3117_1_168 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_226 :
    Nat :=
  ec91734_3117_1_178 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_231 :
    Nat :=
  ec91734_3117_1_197 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_235 :
    Nat :=
  ec91734_3117_1_133 ec91734_3117_1_19

omit h in
@[reducible] noncomputable def ec91734_3117_1_239 :
    Nat :=
  Nat.mul (nat_lit 10000) ec91734_3117_1_163

omit h in
@[reducible] noncomputable def ec91734_3117_1_240 :
    Nat :=
  ec91734_3117_1_122 ec91734_3117_1_13

omit h in
@[reducible] noncomputable def ec91734_3117_1_242 :
    Nat :=
  ec91734_3117_1_173 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_248 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_234

omit h in
@[reducible] noncomputable def ec91734_3117_1_249 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_234

omit h in
@[reducible] noncomputable def ec91734_3117_1_252 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_3117_1_216

omit h in
@[reducible] noncomputable def ec91734_3117_1_256 :
    Nat :=
  Nat.mul (nat_lit 206150144) ec91734_3117_1_203

omit h in
@[reducible] noncomputable def ec91734_3117_1_260 :
    Nat :=
  ec91734_3117_1_169 ec91734_3117_1_42

omit h in
@[reducible] noncomputable def ec91734_3117_1_262 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_3117_1_202

omit h in
@[reducible] noncomputable def ec91734_3117_1_267 :
    Nat :=
  ec91734_3117_1_178 ec91734_3117_1_23

omit h in
@[reducible] noncomputable def ec91734_3117_1_269 :
    Nat :=
  ec91734_3117_1_248 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_272 :
    Nat :=
  Nat.mul (nat_lit 69) ec91734_3117_1_218

omit h in
@[reducible] noncomputable def ec91734_3117_1_275 :
    Nat :=
  ec91734_3117_1_249 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_3117_1_283 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_3117_1_226

omit h in
@[reducible] noncomputable def ec91734_3117_1_285 :
    Nat :=
  Nat.mul (nat_lit 206150144) ec91734_3117_1_215

omit h in
@[reducible] noncomputable def ec91734_3117_1_291 :
    Nat :=
  Nat.mul (nat_lit 8) ec91734_3117_1_240

omit h in
@[reducible] noncomputable def ec91734_3117_1_294 :
    Nat :=
  Nat.mul (nat_lit 404685) ec91734_3117_1_231

omit h in
@[reducible] noncomputable def ec91734_3117_1_295 :
    Nat :=
  ec91734_3117_1_184 ec91734_3117_1_12

omit h in
@[reducible] noncomputable def ec91734_3117_1_300 :
    Nat :=
  ec91734_3117_1_186 ec91734_3117_1_23

omit h in
@[reducible] noncomputable def ec91734_3117_1_303 :
    Nat :=
  ec91734_3117_1_173 ec91734_3117_1_37

omit h in
@[reducible] noncomputable def ec91734_3117_1_304 :
    Nat :=
  ec91734_3117_1_168 ec91734_3117_1_42

omit h in
@[reducible] noncomputable def ec91734_3117_1_305 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec91734_3117_1_242

omit h in
@[reducible] noncomputable def ec91734_3117_1_320 :
    Nat :=
  Nat.mul (nat_lit 7) ec91734_3117_1_275

omit h in
@[reducible] noncomputable def ec91734_3117_1_324 :
    Nat :=
  ec91734_3117_1_168 ec91734_3117_1_103

omit h in
@[reducible] noncomputable def ec91734_3117_1_327 :
    Nat :=
  ec91734_3117_1_179 ec91734_3117_1_96

omit h in
@[reducible] noncomputable def ec91734_3117_1_329 :
    Nat :=
  ec91734_3117_1_178 ec91734_3117_1_87

omit h in
@[reducible] noncomputable def ec91734_3117_1_330 :
    Nat :=
  ec91734_3117_1_169 ec91734_3117_1_103

omit h in
@[reducible] noncomputable def ec91734_3117_1_335 :
    Nat :=
  Nat.mul (nat_lit 100) ec91734_3117_1_304

omit h in
@[reducible] noncomputable def ec91734_3117_1_336 :
    Nat :=
  ec91734_3117_1_249 ec91734_3117_1_4

omit h in
@[reducible] noncomputable def ec91734_3117_1_337 :
    Nat :=
  ec91734_3117_1_184 ec91734_3117_1_96

omit h in
@[reducible] noncomputable def ec91734_3117_1_339 :
    Nat :=
  ec91734_3117_1_197 ec91734_3117_1_89

omit h in
@[reducible] noncomputable def ec91734_3117_1_340 :
    Nat :=
  Nat.mul (nat_lit 206150144) ec91734_3117_1_269

omit h in
@[reducible] noncomputable def ec91734_3117_1_342 :
    Nat :=
  ec91734_3117_1_173 ec91734_3117_1_89

omit h in
@[reducible] noncomputable def ec91734_3117_1_347 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_3117_1_275

omit h in
@[reducible] noncomputable def ec91734_3117_1_352 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_3117_1_267

omit h in
@[reducible] noncomputable def ec91734_3117_1_356 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7)) ec91734_3117_1_252

omit h in
@[reducible] noncomputable def ec91734_3117_1_362 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_3117_1_336

omit h in
@[reducible] noncomputable def ec91734_3117_1_366 :
    Nat :=
  Nat.mul (nat_lit 128) ec91734_3117_1_342

omit h in
@[reducible] noncomputable def ec91734_3117_1_368 :
    Nat :=
  ec91734_3117_1_249 ec91734_3117_1_90

omit h in
@[reducible] noncomputable def ec91734_3117_1_369 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91734_3117_1_339

omit h in
@[reducible] noncomputable def ec91734_3117_1_372 :
    Nat :=
  ec91734_3117_1_248 ec91734_3117_1_90

omit h in
@[reducible] noncomputable def ec91734_3117_1_381 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2061500991)) ec91734_3117_1_347

omit h in
@[reducible] noncomputable def ec91734_3117_1_382 :
    Nat :=
  ec91734_3117_1_249 ec91734_3117_1_152

omit h in
@[reducible] noncomputable def ec91734_3117_1_387 :
    Nat :=
  ec91734_3117_1_248 ec91734_3117_1_152

omit h in
@[reducible] noncomputable def ec91734_3117_1_391 :
    Nat :=
  Nat.mul (nat_lit 10) ec91734_3117_1_372

omit h in
@[reducible] noncomputable def ec91734_3117_1_392 :
    Nat :=
  Nat.mul (nat_lit 64) ec91734_3117_1_368

omit h in
@[reducible] noncomputable def ec91734_3117_1_398 :
    Nat :=
  ec91734_3117_1_14 ec91734_3117_1_362

omit h in
@[reducible] noncomputable def ec91734_3117_1_401 :
    Nat :=
  Nat.add ec91734_3117_1_291 ec91734_3117_1_157

omit h in
@[reducible] noncomputable def ec91734_3117_1_403 :
    Nat :=
  Nat.add ec91734_3117_1_235 ec91734_3117_1_239

omit h in
@[reducible] noncomputable def ec91734_3117_1_421 :
    Nat :=
  Nat.add ec91734_3117_1_206 ec91734_3117_1_300

omit h in
@[reducible] noncomputable def ec91734_3117_1_441 :
    Nat :=
  Nat.add ec91734_3117_1_303 ec91734_3117_1_305

omit h in
@[reducible] noncomputable def ec91734_3117_1_457 :
    Nat :=
  Nat.add ec91734_3117_1_272 ec91734_3117_1_335

omit h in
@[reducible] noncomputable def ec91734_3117_1_461 :
    Nat :=
  Nat.add ec91734_3117_1_260 ec91734_3117_1_324

omit h in
@[reducible] noncomputable def ec91734_3117_1_465 :
    Nat :=
  Nat.add ec91734_3117_1_295 ec91734_3117_1_337

omit h in
@[reducible] noncomputable def ec91734_3117_1_467 :
    Nat :=
  Nat.add ec91734_3117_1_256 ec91734_3117_1_327

omit h in
@[reducible] noncomputable def ec91734_3117_1_477 :
    Nat :=
  Nat.add ec91734_3117_1_294 ec91734_3117_1_366

omit h in
@[reducible] noncomputable def ec91734_3117_1_482 :
    Nat :=
  ec91734_3117_1_6 ec91734_3117_1_461

omit h in
@[reducible] noncomputable def ec91734_3117_1_495 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec91734_3117_1_477

omit h in
@[reducible] noncomputable def ec91734_3117_1_500 :
    Nat :=
  Nat.add ec91734_3117_1_387 ec91734_3117_1_340

omit h in
@[reducible] noncomputable def ec91734_3117_1_505 :
    Nat :=
  Nat.add ec91734_3117_1_391 ec91734_3117_1_320

omit h in
@[reducible] noncomputable def ec91734_3117_1_516 :
    Nat :=
  ec91734_3117_1_14 ec91734_3117_1_500

omit h in
@[reducible] noncomputable def ec91734_3117_1_517 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec91734_3117_1_505

omit h in
@[reducible] noncomputable def ec91734_3117_1_519 :
    Nat :=
  Nat.add ec91734_3117_1_356 ec91734_3117_1_401

omit h in
@[reducible] noncomputable def ec91734_3117_1_524 :
    Nat :=
  Nat.add ec91734_3117_1_421 ec91734_3117_1_329

omit h in
@[reducible] noncomputable def ec91734_3117_1_525 :
    Nat :=
  Nat.add ec91734_3117_1_398 ec91734_3117_1_381

omit h in
@[reducible] noncomputable def ec91734_3117_1_545 :
    Nat :=
  Nat.add ec91734_3117_1_369 ec91734_3117_1_441

omit h in
@[reducible] noncomputable def ec91734_3117_1_564 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127)) ec91734_3117_1_545

omit h in
@[reducible] noncomputable def ec91734_3117_1_602 :
    Nat :=
  Nat.add ec91734_3117_1_352 ec91734_3117_1_524

omit h in
theorem ec91734_3117_1_625 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec91734_3117_1_233 ec91734_3117_1_583 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec91734_3117_1_233 ec91734_3117_1_583) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_233 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec91734_3117_1_233 ec91734_3117_1_583

omit h in
theorem ec91734_3117_1_626 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec91734_3117_1_233 ec91734_3117_1_583 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec91734_3117_1_233 ec91734_3117_1_583) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_233 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec91734_3117_1_233 ec91734_3117_1_583

omit h in
theorem ec91734_3117_1_629 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_624 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_624 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91734_3117_1_624

omit h in
theorem ec91734_3117_1_631 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_624 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_624 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_3117_1_624

omit h in
theorem ec91734_3117_1_633 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_624 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_624 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_3117_1_624 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91734_3117_1_624

omit h in
theorem ec91734_3117_1_634 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_3117_1_624 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_3117_1_624 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_3117_1_624 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91734_3117_1_624

omit h in
theorem ec91734_3117_1_636 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_3117_1_624 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_3117_1_624 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91734_3117_1_624

omit h in
theorem ec91734_3117_1_637 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec91734_3117_1_166 ec91734_3117_1_600 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec91734_3117_1_166 ec91734_3117_1_600) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_166 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec91734_3117_1_166 ec91734_3117_1_600

omit h in
theorem ec91734_3117_1_638 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec91734_3117_1_165 ec91734_3117_1_596 ec91734_3117_1_165 ec91734_3117_1_596 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec91734_3117_1_165 ec91734_3117_1_596

omit h in
theorem ec91734_3117_1_640 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec91734_3117_1_165 ec91734_3117_1_596 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec91734_3117_1_165 ec91734_3117_1_596) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_165 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec91734_3117_1_165 ec91734_3117_1_596

omit h in
theorem ec91734_3117_1_643 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec91734_3117_1_166 ec91734_3117_1_600 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec91734_3117_1_166 ec91734_3117_1_600) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_166 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec91734_3117_1_166 ec91734_3117_1_600

omit h in
theorem ec91734_3117_1_644 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec91734_3117_1_165 ec91734_3117_1_596 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec91734_3117_1_165 ec91734_3117_1_596 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec91734_3117_1_165 ec91734_3117_1_596

omit h in
theorem ec91734_3117_1_648 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec91734_3117_1_165 ec91734_3117_1_596 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec91734_3117_1_165 ec91734_3117_1_596) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_165 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec91734_3117_1_165 ec91734_3117_1_596

omit h in
theorem ec91734_3117_1_651 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_3117_1_641 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_3117_1_641 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91734_3117_1_641

omit h in
theorem ec91734_3117_1_652 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_645 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_645 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91734_3117_1_645

omit h in
theorem ec91734_3117_1_655 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_645 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_645 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_3117_1_645

omit h in
theorem ec91734_3117_1_656 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_3117_1_641

omit h in
theorem ec91734_3117_1_657 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_641 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91734_3117_1_641

omit h in
theorem ec91734_3117_1_658 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3474024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3474024) ec91734_3117_1_141 (ec91734_3117_1_606 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3474024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3474024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3474024) ec91734_3117_1_141 (ec91734_3117_1_606 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_141 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3474024) ec91734_3117_1_141 (ec91734_3117_1_606 P)

omit h in
theorem ec91734_3117_1_664 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3474024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3474024) ec91734_3117_1_141 (ec91734_3117_1_606 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3474024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3474024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3474024) ec91734_3117_1_141 (ec91734_3117_1_606 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_141 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3474024) ec91734_3117_1_141 (ec91734_3117_1_606 P)

omit h in
theorem ec91734_3117_1_667 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_663 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_663 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_3117_1_663 P)

omit h in
theorem ec91734_3117_1_668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_663 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_663 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_3117_1_663 P)

omit h in
theorem ec91734_3117_1_669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_663 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_663 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_3117_1_663 P)

omit h in
theorem ec91734_3117_1_676 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec91734_3117_1_659 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_3117_1_659 P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_3117_1_659 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec91734_3117_1_659 P))) (And (@LT.lt.{0} Real Real.instLT (ec91734_3117_1_659 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec91734_3117_1_659 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_3117_1_659 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec91734_3117_1_659 P))) (@LE.le.{0} Real Real.instLE (ec91734_3117_1_659 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec91734_3117_1_659 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec91734_3117_1_659 P)

omit h in
theorem ec91734_3117_1_683 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 ec91734_3117_1_621 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec91734_3117_1_145 ec91734_3117_1_621) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_145 d) :=
  ec91734_3117_1_198 ec91734_3117_1_621

omit h in
theorem ec91734_3117_1_687 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 ec91734_3117_1_621 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec91734_3117_1_145 ec91734_3117_1_621) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_145 d) :=
  ec91734_3117_1_205 ec91734_3117_1_621

omit h in
theorem ec91734_3117_1_691 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_681 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_681 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91734_3117_1_681

omit h in
theorem ec91734_3117_1_692 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_681 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_681 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_3117_1_681

omit h in
theorem ec91734_3117_1_699 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_614 P) ec91734_3117_1_252 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_614 P) (Nat.mul (Nat.succ n) ec91734_3117_1_252) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_3117_1_614 P) ec91734_3117_1_252

omit h in
theorem ec91734_3117_1_701 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 (ec91734_3117_1_647 P) ec91734_3117_1_145 (ec91734_3117_1_647 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_217 (ec91734_3117_1_647 P)

omit h in
theorem ec91734_3117_1_704 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 (ec91734_3117_1_647 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 (ec91734_3117_1_647 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_230 (ec91734_3117_1_647 P)

omit h in
theorem ec91734_3117_1_707 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 (ec91734_3117_1_647 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec91734_3117_1_145 (ec91734_3117_1_647 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_145 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_205 (ec91734_3117_1_647 P)

omit h in
theorem ec91734_3117_1_708 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 (ec91734_3117_1_647 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec91734_3117_1_145 (ec91734_3117_1_647 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_145 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_198 (ec91734_3117_1_647 P)

omit h in
theorem ec91734_3117_1_709 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_702 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_702 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_3117_1_702 P)

omit h in
theorem ec91734_3117_1_713 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_702 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_702 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_3117_1_702 P)

omit h in
@[reducible] noncomputable def ec91734_3117_1_716 :
    Nat :=
  Nat.add ec91734_3117_1_516 ec91734_3117_1_517

omit h in
theorem ec91734_3117_1_725 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) {a₂ : Real} (f : Real → Prop), @Eq.{1} Real (ec91734_3117_1_720 P u) a₂ → @Eq.{1} Prop (f (ec91734_3117_1_720 P u)) (f a₂) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ @ec91734_3117_1_10 (ec91734_3117_1_720 P u)

omit h in
theorem ec91734_3117_1_729 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_624 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_3117_1_113) ec91734_3117_1_302 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_3117_1_624 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec91734_3117_1_113)) (Nat.mul n ec91734_3117_1_302) :=
  ec91734_3117_1_631 ec91734_3117_1_113 ec91734_3117_1_302

omit h in
theorem ec91734_3117_1_730 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106119299584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106119299584) ec91734_3117_1_149 (ec91734_3117_1_697 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106119299584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106119299584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106119299584) ec91734_3117_1_149 (ec91734_3117_1_697 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_149 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 106119299584) ec91734_3117_1_149 (ec91734_3117_1_697 P)

omit h in
theorem ec91734_3117_1_732 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106119299584) ec91734_3117_1_149 (ec91734_3117_1_697 P) ec91734_3117_1_149 (ec91734_3117_1_697 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 106119299584) ec91734_3117_1_149 (ec91734_3117_1_697 P)

omit h in
theorem ec91734_3117_1_734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106119299584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106119299584) ec91734_3117_1_149 (ec91734_3117_1_697 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106119299584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106119299584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106119299584) ec91734_3117_1_149 (ec91734_3117_1_697 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_149 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 106119299584) ec91734_3117_1_149 (ec91734_3117_1_697 P)

omit h in
theorem ec91734_3117_1_735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106119299584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106119299584) ec91734_3117_1_149 (ec91734_3117_1_697 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106119299584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106119299584) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106119299584) ec91734_3117_1_149 (ec91734_3117_1_697 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 106119299584) ec91734_3117_1_149 (ec91734_3117_1_697 P)

omit h in
theorem ec91734_3117_1_736 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_731 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_731 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_3117_1_731 P)

omit h in
theorem ec91734_3117_1_738 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_731 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_731 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_3117_1_731 P)

omit h in
theorem ec91734_3117_1_740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_731 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_731 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_3117_1_731 P)

omit h in
theorem ec91734_3117_1_741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 824600584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600584) ec91734_3117_1_155 (ec91734_3117_1_706 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 824600584) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600584) ec91734_3117_1_155 (ec91734_3117_1_706 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 824600584) ec91734_3117_1_155 (ec91734_3117_1_706 P)

omit h in
theorem ec91734_3117_1_742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 824600584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600584) ec91734_3117_1_155 (ec91734_3117_1_706 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 824600584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 824600584) ec91734_3117_1_155 (ec91734_3117_1_706 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_155 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 824600584) ec91734_3117_1_155 (ec91734_3117_1_706 P)

omit h in
theorem ec91734_3117_1_743 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 824600584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600584) ec91734_3117_1_155 (ec91734_3117_1_706 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 824600584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 824600584) ec91734_3117_1_155 (ec91734_3117_1_706 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_155 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 824600584) ec91734_3117_1_155 (ec91734_3117_1_706 P)

omit h in
theorem ec91734_3117_1_745 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_731 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_731 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_731 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_3117_1_731 P)

omit h in
theorem ec91734_3117_1_746 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600584) ec91734_3117_1_155 (ec91734_3117_1_706 P) ec91734_3117_1_155 (ec91734_3117_1_706 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 824600584) ec91734_3117_1_155 (ec91734_3117_1_706 P)

omit h in
theorem ec91734_3117_1_748 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8246008400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8246008400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8246008400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u)

omit h in
theorem ec91734_3117_1_750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u) ec91734_3117_1_234 (ec91734_3117_1_703 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u)

omit h in
theorem ec91734_3117_1_751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8246008400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8246008400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8246008400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_234 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u)

omit h in
theorem ec91734_3117_1_752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8246008400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8246008400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8246008400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_234 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u)

omit h in
theorem ec91734_3117_1_755 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_749 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_3117_1_749 P u)

omit h in
theorem ec91734_3117_1_756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_749 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_749 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_749 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_3117_1_749 P u)

omit h in
theorem ec91734_3117_1_757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_749 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_749 P u) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_749 P u) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_3117_1_749 P u)

omit h in
theorem ec91734_3117_1_758 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_749 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_749 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_3117_1_749 P u)

omit h in
theorem ec91734_3117_1_759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_749 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_749 P u) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_3117_1_749 P u)

omit h in
theorem ec91734_3117_1_760 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_749 P u) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_749 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_3117_1_749 P u)

omit h in
theorem ec91734_3117_1_771 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec91734_3117_1_766 P u) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec91734_3117_1_766 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_11 (ec91734_3117_1_766 P u)

omit h in
theorem ec91734_3117_1_772 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec91734_3117_1_765 P u)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_38 (ec91734_3117_1_765 P u)

omit h in
theorem ec91734_3117_1_773 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec91734_3117_1_765 P u) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec91734_3117_1_765 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_11 (ec91734_3117_1_765 P u)

omit h in
theorem ec91734_3117_1_778 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_614 P) ec91734_3117_1_356 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_614 P) ec91734_3117_1_401 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_614 P) (Nat.add ec91734_3117_1_356 ec91734_3117_1_401) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_3117_1_614 P) ec91734_3117_1_356 ec91734_3117_1_401

omit h in
theorem ec91734_3117_1_788 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_731 P) ec91734_3117_1_113 ec91734_3117_1_242 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_731 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec91734_3117_1_113) (Nat.mul n ec91734_3117_1_242) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_740 P ec91734_3117_1_113 ec91734_3117_1_242

omit h in
theorem ec91734_3117_1_825 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_3117_1_591 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_3117_1_679 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_3117_1_591 P) (ec91734_3117_1_679 P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_3117_1_591 P) → @LT.lt.{0} Real Real.instLT (ec91734_3117_1_679 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_3117_1_591 P) (ec91734_3117_1_679 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec91734_3117_1_591 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_3117_1_679 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_3117_1_591 P) (ec91734_3117_1_679 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec91734_3117_1_591 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec91734_3117_1_679 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_3117_1_591 P) (ec91734_3117_1_679 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_3117_1_591 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_3117_1_679 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_3117_1_591 P) (ec91734_3117_1_679 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_3117_1_591 P) → @LE.le.{0} Real Real.instLE (ec91734_3117_1_679 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_3117_1_591 P) (ec91734_3117_1_679 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91734_3117_1_591 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_3117_1_679 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_3117_1_591 P) (ec91734_3117_1_679 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91734_3117_1_591 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec91734_3117_1_679 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_3117_1_591 P) (ec91734_3117_1_679 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_3117_1_591 P) → @LE.le.{0} Real Real.instLE (ec91734_3117_1_591 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_3117_1_591 P) (ec91734_3117_1_679 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_3117_1_679 P) → @LE.le.{0} Real Real.instLE (ec91734_3117_1_679 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_3117_1_591 P) (ec91734_3117_1_679 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_3117_1_591 P) (ec91734_3117_1_679 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_3117_1_591 P) (ec91734_3117_1_679 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_3117_1_591 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_3117_1_679 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_3117_1_591 P) (ec91734_3117_1_679 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_3117_1_591 P) (ec91734_3117_1_679 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_3117_1_591 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_3117_1_679 P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec91734_3117_1_591 P) (ec91734_3117_1_679 P)

omit h in
theorem ec91734_3117_1_828 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_3117_1_670 P) ec91734_3117_1_432) (ec91734_3117_1_670 P) Bool.false (nat_lit 1) (nat_lit 10000) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec91734_3117_1_670 P) ec91734_3117_1_432 Bool.false (nat_lit 1) (nat_lit 10000) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec91734_3117_1_409 Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000)))

omit h in
theorem ec91734_3117_1_840 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 (ec91734_3117_1_526 P) ec91734_3117_1_86 (ec91734_3117_1_423 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_576 P ec91734_3117_1_86 (ec91734_3117_1_136 P) (ec91734_3117_1_423 P) (ec91734_3117_1_575 P)

omit h in
theorem ec91734_3117_1_849 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec91734_3117_1_594 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec91734_3117_1_520 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91734_3117_1_594 P) (ec91734_3117_1_520 P) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec91734_3117_1_113 (ec91734_3117_1_520 P) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

omit h in
theorem ec91734_3117_1_857 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_3117_1_142 (ec91734_3117_1_848 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_3117_1_142 (ec91734_3117_1_848 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_142 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec91734_3117_1_142 (ec91734_3117_1_848 P)

omit h in
theorem ec91734_3117_1_858 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_3117_1_142 (ec91734_3117_1_848 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec91734_3117_1_142 (ec91734_3117_1_848 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_142 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec91734_3117_1_142 (ec91734_3117_1_848 P)

omit h in
theorem ec91734_3117_1_860 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_3117_1_142 (ec91734_3117_1_848 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_3117_1_142 (ec91734_3117_1_848 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec91734_3117_1_142 (ec91734_3117_1_848 P)

omit h in
theorem ec91734_3117_1_862 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_3117_1_142 (ec91734_3117_1_848 P) ec91734_3117_1_142 (ec91734_3117_1_848 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec91734_3117_1_142 (ec91734_3117_1_848 P)

omit h in
theorem ec91734_3117_1_866 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_865 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_3117_1_865 P)

omit h in
theorem ec91734_3117_1_867 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_865 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_865 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_865 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_3117_1_865 P)

omit h in
theorem ec91734_3117_1_869 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec91734_3117_1_864 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec91734_3117_1_864 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_11 (ec91734_3117_1_864 P)

omit h in
theorem ec91734_3117_1_879 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec91734_3117_1_79 (ec91734_3117_1_590 P) ec91734_3117_1_13 (ec91734_3117_1_528 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 36) ec91734_3117_1_79 (ec91734_3117_1_590 P) ec91734_3117_1_13 (ec91734_3117_1_105 P) (ec91734_3117_1_528 P) (ec91734_3117_1_616 P)

omit h in
theorem ec91734_3117_1_880 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec91734_3117_1_79 (ec91734_3117_1_590 P)) (ec91734_3117_1_105 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_79 ec91734_3117_1_13) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_612 P ec91734_3117_1_13 (ec91734_3117_1_105 P) (ec91734_3117_1_528 P) (ec91734_3117_1_616 P)

omit h in
theorem ec91734_3117_1_888 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) {b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_313 (ec91734_3117_1_871 P)) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_313 b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_313 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec91734_3117_1_871 P) b₂)) d :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @ec91734_3117_1_379 (ec91734_3117_1_871 P)

omit h in
theorem ec91734_3117_1_897 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec91734_3117_1_165 ec91734_3117_1_596 ec91734_3117_1_103 ec91734_3117_1_533 :=
  ec91734_3117_1_644 ec91734_3117_1_103 ec91734_3117_1_73 ec91734_3117_1_533 ec91734_3117_1_638

omit h in
theorem ec91734_3117_1_905 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3474024) ec91734_3117_1_141 (ec91734_3117_1_606 P) ec91734_3117_1_92 (ec91734_3117_1_422 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_662 P ec91734_3117_1_92 (ec91734_3117_1_434 P) (ec91734_3117_1_422 P) (ec91734_3117_1_660 P)

omit h in
theorem ec91734_3117_1_907 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec91734_3117_1_91 (ec91734_3117_1_898 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec91734_3117_1_91 (ec91734_3117_1_898 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_91 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec91734_3117_1_91 (ec91734_3117_1_898 P)

omit h in
theorem ec91734_3117_1_910 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec91734_3117_1_91 (ec91734_3117_1_898 P) ec91734_3117_1_91 (ec91734_3117_1_898 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec91734_3117_1_91 (ec91734_3117_1_898 P)

omit h in
theorem ec91734_3117_1_912 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec91734_3117_1_91 (ec91734_3117_1_898 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec91734_3117_1_91 (ec91734_3117_1_898 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_91 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec91734_3117_1_91 (ec91734_3117_1_898 P)

omit h in
theorem ec91734_3117_1_916 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec91734_3117_1_911 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec91734_3117_1_911 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_11 (ec91734_3117_1_911 P)

omit h in
theorem ec91734_3117_1_917 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec91734_3117_1_913 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec91734_3117_1_913 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_11 (ec91734_3117_1_913 P)

omit h in
theorem ec91734_3117_1_919 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec91734_3117_1_913 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_38 (ec91734_3117_1_913 P)

omit h in
theorem ec91734_3117_1_929 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 (ec91734_3117_1_526 P) ec91734_3117_1_49 ec91734_3117_1_286 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_576 P ec91734_3117_1_49 (ec91734_3117_1_107 P) ec91734_3117_1_286 (ec91734_3117_1_840 P)

omit h in
theorem ec91734_3117_1_932 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 (ec91734_3117_1_647 P) ec91734_3117_1_86 (ec91734_3117_1_442 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_704 P ec91734_3117_1_86 ec91734_3117_1_471 (ec91734_3117_1_442 P) (ec91734_3117_1_701 P)

omit h in
theorem ec91734_3117_1_945 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106119299584) ec91734_3117_1_149 (ec91734_3117_1_697 P) ec91734_3117_1_89 (ec91734_3117_1_530 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_735 P ec91734_3117_1_89 (ec91734_3117_1_434 P) (ec91734_3117_1_530 P) (ec91734_3117_1_732 P)

omit h in
theorem ec91734_3117_1_946 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec91734_3117_1_520 P) (ec91734_3117_1_594 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec91734_3117_1_594 P) (ec91734_3117_1_520 P) (ec91734_3117_1_849 P)

omit h in
theorem ec91734_3117_1_948 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600584) ec91734_3117_1_155 (ec91734_3117_1_706 P) ec91734_3117_1_96 (ec91734_3117_1_548 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_741 P ec91734_3117_1_96 (ec91734_3117_1_416 P) (ec91734_3117_1_548 P) (ec91734_3117_1_746 P)

omit h in
theorem ec91734_3117_1_951 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u) ec91734_3117_1_152 ec91734_3117_1_610 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_748 P u ec91734_3117_1_152 (ec91734_3117_1_94 P u) ec91734_3117_1_610 (ec91734_3117_1_750 P u)

omit h in
theorem ec91734_3117_1_965 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec91734_3117_1_79 (ec91734_3117_1_590 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_501 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_79 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_615 P (nat_lit 1) (ec91734_3117_1_501 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec91734_3117_1_879 P)

omit h in
theorem ec91734_3117_1_966 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3474024) ec91734_3117_1_141 (ec91734_3117_1_606 P) ec91734_3117_1_45 ec91734_3117_1_268 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_662 P ec91734_3117_1_45 (ec91734_3117_1_107 P) ec91734_3117_1_268 (ec91734_3117_1_905 P)

omit h in
theorem ec91734_3117_1_969 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec91734_3117_1_165 ec91734_3117_1_596 ec91734_3117_1_42 ec91734_3117_1_290 :=
  ec91734_3117_1_644 ec91734_3117_1_42 ec91734_3117_1_430 ec91734_3117_1_290 ec91734_3117_1_897

omit h in
theorem ec91734_3117_1_974 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 9999) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec91734_3117_1_786 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec91734_3117_1_670 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91734_3117_1_786 P) (ec91734_3117_1_670 P) Bool.false (nat_lit 1) (nat_lit 9999) (ec91734_3117_1_828 P)

omit h in
theorem ec91734_3117_1_977 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_3117_1_145 (ec91734_3117_1_647 P) ec91734_3117_1_49 ec91734_3117_1_286 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_704 P ec91734_3117_1_49 (ec91734_3117_1_136 P) ec91734_3117_1_286 (ec91734_3117_1_932 P)

omit h in
theorem ec91734_3117_1_979 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_313 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec91734_3117_1_785 P) ec91734_3117_1_318) ec91734_3117_1_308)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec91734_3117_1_785 P) ec91734_3117_1_318) ec91734_3117_1_313) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_541 (ec91734_3117_1_785 P) ec91734_3117_1_318 ec91734_3117_1_861

omit h in
theorem ec91734_3117_1_982 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (b₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec91734_3117_1_864 P) ec91734_3117_1_315) (ec91734_3117_1_864 P) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec91734_3117_1_864 P) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ ec91734_3117_1_315)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ (ec91734_3117_1_864 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @ec91734_3117_1_15 (ec91734_3117_1_864 P) ec91734_3117_1_315 (ec91734_3117_1_864 P)

omit h in
theorem ec91734_3117_1_998 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106119299584) ec91734_3117_1_149 (ec91734_3117_1_697 P) ec91734_3117_1_37 ec91734_3117_1_264 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_735 P ec91734_3117_1_37 (ec91734_3117_1_416 P) ec91734_3117_1_264 (ec91734_3117_1_945 P)

omit h in
theorem ec91734_3117_1_999 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600584) ec91734_3117_1_155 (ec91734_3117_1_706 P) ec91734_3117_1_12 ec91734_3117_1_254 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_741 P ec91734_3117_1_12 (ec91734_3117_1_436 P) ec91734_3117_1_254 (ec91734_3117_1_948 P)

omit h in
theorem ec91734_3117_1_1000 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u) ec91734_3117_1_90 ec91734_3117_1_451 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_748 P u ec91734_3117_1_90 ec91734_3117_1_430 ec91734_3117_1_451 (ec91734_3117_1_951 P u)

omit h in
theorem ec91734_3117_1_1003 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec91734_3117_1_233 ec91734_3117_1_583) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_3117_1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_233 (nat_lit 1)) :=
  ec91734_3117_1_626 (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec91734_3117_1_990

omit h in
theorem ec91734_3117_1_1005 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106119299584) ec91734_3117_1_149 (ec91734_3117_1_697 P)) ec91734_3117_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_149 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_730 P (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 106119299584)) (ec91734_3117_1_998 P)

omit h in
theorem ec91734_3117_1_1006 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_3117_1_142 (ec91734_3117_1_848 P) ec91734_3117_1_87 (ec91734_3117_1_688 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_860 P ec91734_3117_1_87 (ec91734_3117_1_659 P) (ec91734_3117_1_688 P) (ec91734_3117_1_862 P)

omit h in
theorem ec91734_3117_1_1010 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u) ec91734_3117_1_4 ec91734_3117_1_257 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_748 P u ec91734_3117_1_4 ec91734_3117_1_190 ec91734_3117_1_257 (ec91734_3117_1_1000 P u)

omit h in
theorem ec91734_3117_1_1013 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_3117_1_132 (ec91734_3117_1_659 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @id.{0} (@LT.lt.{0} Real Real.instLT ec91734_3117_1_132 (ec91734_3117_1_659 P)) (@lt_add_of_lt_of_nonneg.{0} Real (@AddMonoid.toAddZeroClass.{0} Real Real.instAddMonoid) ec91734_3117_1_26 ec91734_3117_1_84 (ec91734_3117_1_591 P) ec91734_3117_1_132 ec91734_3117_1_113 ec91734_3117_1_571 (@Mathlib.Meta.Positivity.div_nonneg_of_pos_of_nonneg.{0} Real ec91734_3117_1_161 Real.partialOrder ec91734_3117_1_113 (ec91734_3117_1_501 P) ec91734_3117_1_452 ec91734_3117_1_571 (@mul_nonneg.{0} Real ec91734_3117_1_29 ec91734_3117_1_402 (ec91734_3117_1_105 P) ec91734_3117_1_26 (@IsOrderedRing.toPosMulMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing) (@le_of_lt.{0} Real ec91734_3117_1_26 ec91734_3117_1_132 ec91734_3117_1_402 (@Mathlib.Meta.Positivity.pos_of_isNat.{0} Real ec91734_3117_1_402 (nat_lit 8) Real.semiring Real.partialOrder Real.instIsOrderedRing Real.instNontrivial (@ec91734_3117_1_147 ec91734_3117_1_402 (nat_lit 8) (@Eq.refl.{1} Real (ec91734_3117_1_39 (ec91734_3117_1_59 ec91734_3117_1_153 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 6)))))) (@Eq.refl.{1} Bool (ec91734_3117_1_123 (nat_lit 8))))) (@Nat.cast_nonneg'.{0} Real ec91734_3117_1_101 Real.partialOrder ec91734_3117_1_84 Real.instZeroLEOneClass (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))))

omit h in
theorem ec91734_3117_1_1015 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec91734_3117_1_91 (ec91734_3117_1_898 P) ec91734_3117_1_19 (ec91734_3117_1_795 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec91734_3117_1_91 (ec91734_3117_1_898 P) ec91734_3117_1_19 (ec91734_3117_1_675 P) (ec91734_3117_1_795 P) (ec91734_3117_1_910 P)

omit h in
theorem ec91734_3117_1_1018 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Ne.{1} Real (ec91734_3117_1_659 P) ec91734_3117_1_132 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @ec91734_3117_1_57 (ec91734_3117_1_659 P) ec91734_3117_1_132 (ec91734_3117_1_1013 P)

omit h in
theorem ec91734_3117_1_1019 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u)) ec91734_3117_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_234 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_752 P u (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8246008400)) (ec91734_3117_1_1010 P u)

omit h in
theorem ec91734_3117_1_1022 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec91734_3117_1_142 (ec91734_3117_1_848 P) ec91734_3117_1_23 ec91734_3117_1_289 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_860 P ec91734_3117_1_23 (ec91734_3117_1_594 P) ec91734_3117_1_289 (ec91734_3117_1_1006 P)

omit h in
theorem ec91734_3117_1_1025 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_614 P) (Nat.add ec91734_3117_1_291 ec91734_3117_1_157) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_3117_1_614 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec91734_3117_1_105 P)) (ec91734_3117_1_501 P) ec91734_3117_1_291 ec91734_3117_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_3117_1_614 P) (ec91734_3117_1_105 P) ec91734_3117_1_240 (nat_lit 8) (ec91734_3117_1_615 P ec91734_3117_1_13 (ec91734_3117_1_105 P) (ec91734_3117_1_528 P) (ec91734_3117_1_616 P))) (ec91734_3117_1_612 P (nat_lit 1) (ec91734_3117_1_501 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec91734_3117_1_879 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91734_3117_1_501 P) (ec91734_3117_1_105 P) Bool.false (nat_lit 8) (nat_lit 0) (ec91734_3117_1_494 P))

omit h in
theorem ec91734_3117_1_1030 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_3117_1_62 P u) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec91734_3117_1_630 P u) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ @ec91734_3117_1_58 (ec91734_3117_1_630 P u) (ec91734_3117_1_62 P u) ec91734_3117_1_318 ec91734_3117_1_355 (@Eq.mpr.{0} (@Eq.{1} Real (ec91734_3117_1_630 P u) (ec91734_3117_1_630 P u)) (@Eq.{1} Real (ec91734_3117_1_630 P u) (ec91734_3117_1_630 P u)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec91734_3117_1_630 P u) (ec91734_3117_1_630 P u)) (@Eq.{1} Real (ec91734_3117_1_630 P u) (ec91734_3117_1_630 P u))) (ec91734_3117_1_472 (fun (_a : Real) ↦ @Eq.{1} Real (ec91734_3117_1_630 P u) (ec91734_3117_1_577 P u _a)) ec91734_3117_1_556)) (@Eq.refl.{1} Real (ec91734_3117_1_630 P u)))

omit h in
theorem ec91734_3117_1_1045 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_3117_1_466 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec91734_3117_1_99 ec91734_3117_1_560 (Nat.add ec91734_3117_1_309 ec91734_3117_1_408) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_3117_1_466 (nat_lit 0) (ec91734_3117_1_121 ec91734_3117_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec91734_3117_1_601) (ec91734_3117_1_597 ec91734_3117_1_31 ec91734_3117_1_466 ec91734_3117_1_298 ec91734_3117_1_599) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91734_3117_1_601 ec91734_3117_1_309 ec91734_3117_1_408 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91734_3117_1_601 ec91734_3117_1_219 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91734_3117_1_601 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_3117_1_113 (nat_lit 0) ec91734_3117_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec91734_3117_1_601) (ec91734_3117_1_598 (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec91734_3117_1_855) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91734_3117_1_601 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec91734_3117_1_113) ec91734_3117_1_466 ec91734_3117_1_238 ec91734_3117_1_214 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_3117_1_601 ec91734_3117_1_113 ec91734_3117_1_139 (nat_lit 1000000) (ec91734_3117_1_597 (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec91734_3117_1_855)) (ec91734_3117_1_598 ec91734_3117_1_31 ec91734_3117_1_466 ec91734_3117_1_298 ec91734_3117_1_599) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec91734_3117_1_466 ec91734_3117_1_113 Bool.false (nat_lit 1000000) (nat_lit 0) ec91734_3117_1_437)))

omit h in
theorem ec91734_3117_1_1047 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField)))))) ec91734_3117_1_433 (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@DivisionRing.toDivInvMonoid.{0} Real (@Field.toDivisionRing.{0} Real Real.instField)))) (ec91734_3117_1_670 P) ec91734_3117_1_409)) (ec91734_3117_1_802 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Mathlib.Tactic.CancelDenoms.div_subst.{0} Real Real.instField ec91734_3117_1_411 ec91734_3117_1_433 ec91734_3117_1_433 (ec91734_3117_1_670 P) ec91734_3117_1_409 (ec91734_3117_1_802 P) (@rfl.{1} Real (ec91734_3117_1_544 (ec91734_3117_1_670 P))) (@Mathlib.Meta.NormNum.isNat_eq_true.{0} Real (@Mathlib.Meta.NormNum.instAddMonoidWithOne'.{0} Real ec91734_3117_1_146) ec91734_3117_1_618 ec91734_3117_1_411 (nat_lit 1) (@ec91734_3117_1_213 ec91734_3117_1_618 (nat_lit 1) (@Mathlib.Meta.NormNum.isNNRat_div.{0} Real ec91734_3117_1_80 ec91734_3117_1_433 ec91734_3117_1_409 (nat_lit 1) (nat_lit 1) (@ec91734_3117_1_222 (ec91734_3117_1_70 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec91734_3117_1_200)) ec91734_3117_1_433 ec91734_3117_1_531) (nat_lit 1) (@ec91734_3117_1_213 (ec91734_3117_1_296 ec91734_3117_1_433 ec91734_3117_1_531) (nat_lit 1) (@Mathlib.Meta.NormNum.isNNRat_mul.{0} Real ec91734_3117_1_146 ec91734_3117_1_296 ec91734_3117_1_433 ec91734_3117_1_531 (nat_lit 10000) (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 10000) (nat_lit 1) (nat_lit 10000) ec91734_3117_1_375 (@ec91734_3117_1_222 ec91734_3117_1_433 (nat_lit 10000) ec91734_3117_1_593) (@Mathlib.Meta.NormNum.isNNRat_inv_pos.{0} Real ec91734_3117_1_80 (@FloorSemiring.instCharZero.{0} Real Real.semiring Real.partialOrder ec91734_3117_1_106) ec91734_3117_1_409 (nat_lit 9999) (nat_lit 1) (@ec91734_3117_1_222 ec91734_3117_1_409 (nat_lit 10000) ec91734_3117_1_573)) (@Eq.refl.{1} Nat (Nat.mul (nat_lit 10000) (nat_lit 1))) ec91734_3117_1_48))))) ec91734_3117_1_515) (@Mathlib.Meta.NormNum.isNat_eq_true.{0} Real ec91734_3117_1_101 (ec91734_3117_1_529 ec91734_3117_1_433) ec91734_3117_1_433 (nat_lit 10000) (@Mathlib.Meta.NormNum.isNat_mul.{0} Real Real.semiring ec91734_3117_1_296 ec91734_3117_1_411 ec91734_3117_1_433 (nat_lit 1) (nat_lit 10000) (nat_lit 10000) ec91734_3117_1_375 ec91734_3117_1_515 ec91734_3117_1_593 ec91734_3117_1_48) ec91734_3117_1_593)

omit h in
theorem ec91734_3117_1_1049 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_3117_1_105 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_3117_1_466 (ec91734_3117_1_105 P) ec91734_3117_1_1045 (ec91734_3117_1_480 P)

omit h in
theorem ec91734_3117_1_1050 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91734_3117_1_466) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_3117_1_105 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec91734_3117_1_466 (ec91734_3117_1_105 P) (ec91734_3117_1_480 P) ec91734_3117_1_1045

omit h in
theorem ec91734_3117_1_1051 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_3117_1_105 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_3117_1_36 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91734_3117_1_105 P) (ec91734_3117_1_36 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1 (ec91734_3117_1_1049 P)

omit h in
theorem ec91734_3117_1_1058 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88062214686593754629687738368) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88062214686593754629687738368) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88062214686593754629687738368) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)

omit h in
theorem ec91734_3117_1_1060 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)

omit h in
theorem ec91734_3117_1_1061 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88062214686593754629687738368) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88062214686593754629687738368) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88062214686593754629687738368) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)

omit h in
theorem ec91734_3117_1_1062 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88062214686593754629687738368) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88062214686593754629687738368) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88062214686593754629687738368) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)

omit h in
theorem ec91734_3117_1_1063 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_3117_1_1059 P u)

omit h in
theorem ec91734_3117_1_1064 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_3117_1_1059 P u)

omit h in
theorem ec91734_3117_1_1065 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec91734_3117_1_1059 P u)

omit h in
theorem ec91734_3117_1_1066 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_3117_1_1059 P u)

omit h in
theorem ec91734_3117_1_1067 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_3117_1_1059 P u)

omit h in
theorem ec91734_3117_1_1068 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_3117_1_1059 P u)

omit h in
theorem ec91734_3117_1_1069 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec91734_3117_1_1059 P u)

omit h in
theorem ec91734_3117_1_1070 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_3117_1_1059 P u)

omit h in
theorem ec91734_3117_1_1071 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_3117_1_1059 P u)

omit h in
theorem ec91734_3117_1_1072 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_3117_1_1059 P u)

omit h in
theorem ec91734_3117_1_1073 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_1059 P u) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_3117_1_1059 P u)

omit h in
theorem ec91734_3117_1_1077 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91734_3117_1_785 P) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec91734_3117_1_871 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @ec91734_3117_1_58 (ec91734_3117_1_871 P) (ec91734_3117_1_785 P) ec91734_3117_1_318 ec91734_3117_1_355 (@Eq.mpr.{0} (@Eq.{1} Real (ec91734_3117_1_871 P) (ec91734_3117_1_871 P)) (@Eq.{1} Real (ec91734_3117_1_871 P) (ec91734_3117_1_871 P)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec91734_3117_1_871 P) (ec91734_3117_1_871 P)) (@Eq.{1} Real (ec91734_3117_1_871 P) (ec91734_3117_1_871 P))) (ec91734_3117_1_472 (fun (_a : Real) ↦ @Eq.{1} Real (ec91734_3117_1_871 P) (ec91734_3117_1_850 P _a)) ec91734_3117_1_556)) (@Eq.refl.{1} Real (ec91734_3117_1_871 P)))

omit h in
theorem ec91734_3117_1_1080 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_411 (ec91734_3117_1_670 P)) (ec91734_3117_1_864 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @ec91734_3117_1_666 (ec91734_3117_1_670 P) (ec91734_3117_1_864 P) (ec91734_3117_1_864 P) ec91734_3117_1_650 (@ec91734_3117_1_58 (ec91734_3117_1_832 P) (ec91734_3117_1_670 P) ec91734_3117_1_318 ec91734_3117_1_355 (@Eq.mpr.{0} (@Eq.{1} Real (ec91734_3117_1_832 P) (ec91734_3117_1_832 P)) (@Eq.{1} Real (ec91734_3117_1_832 P) (ec91734_3117_1_832 P)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec91734_3117_1_832 P) (ec91734_3117_1_832 P)) (@Eq.{1} Real (ec91734_3117_1_832 P) (ec91734_3117_1_832 P))) (ec91734_3117_1_472 (fun (_a : Real) ↦ @Eq.{1} Real (ec91734_3117_1_832 P) (ec91734_3117_1_810 P _a)) ec91734_3117_1_556)) (@Eq.refl.{1} Real (ec91734_3117_1_832 P)))) (@ec91734_3117_1_479 (ec91734_3117_1_864 P) (ec91734_3117_1_864 P) ec91734_3117_1_315 (ec91734_3117_1_864 P) (@ec91734_3117_1_371 (ec91734_3117_1_832 P) ec91734_3117_1_315 (ec91734_3117_1_832 P) ec91734_3117_1_315 (ec91734_3117_1_864 P) (ec91734_3117_1_543 (ec91734_3117_1_670 P) ec91734_3117_1_318 ec91734_3117_1_863) ec91734_3117_1_367 (ec91734_3117_1_869 P)) (ec91734_3117_1_38 (ec91734_3117_1_864 P)) (ec91734_3117_1_869 P))

omit h in
theorem ec91734_3117_1_1081 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_623 (ec91734_3117_1_1055 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_623 ec91734_3117_1_76 (ec91734_3117_1_1055 P u) (ec91734_3117_1_1060 P u)

omit h in
theorem ec91734_3117_1_1082 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) ec91734_3117_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_623) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_623 ec91734_3117_1_76 (ec91734_3117_1_1055 P u) (ec91734_3117_1_1060 P u)

omit h in
theorem ec91734_3117_1_1083 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec91734_3117_1_229 (ec91734_3117_1_591 P) (ec91734_3117_1_659 P)) (ec91734_3117_1_670 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec91734_3117_1_229 (ec91734_3117_1_591 P) (ec91734_3117_1_659 P)) (ec91734_3117_1_670 P)) (@LE.le.{0} Real Real.instLE (ec91734_3117_1_229 (ec91734_3117_1_724 P) (ec91734_3117_1_659 P)) (ec91734_3117_1_670 P)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec91734_3117_1_229 (ec91734_3117_1_591 P) (ec91734_3117_1_659 P)) (ec91734_3117_1_670 P)) (@LE.le.{0} Real Real.instLE (ec91734_3117_1_229 (ec91734_3117_1_724 P) (ec91734_3117_1_659 P)) (ec91734_3117_1_670 P))) (@ec91734_3117_1_10 (ec91734_3117_1_591 P) (ec91734_3117_1_724 P) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec91734_3117_1_229 _a (ec91734_3117_1_659 P)) (ec91734_3117_1_670 P)) (@Eq.symm.{1} Real (ec91734_3117_1_69 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real ec91734_3117_1_88)) (ec91734_3117_1_75 (@instHAdd.{0} Real (@AddZero.toAdd.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@SubNegMonoid.toAddMonoid.{0} Real ec91734_3117_1_88))))) ec91734_3117_1_113 (ec91734_3117_1_591 P)) ec91734_3117_1_113) (ec91734_3117_1_591 P) (@add_sub_cancel_left.{0} Real Real.instAddCommGroup ec91734_3117_1_113 (ec91734_3117_1_591 P))))) (@Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec91734_3117_1_229 (ec91734_3117_1_724 P) (ec91734_3117_1_659 P)) (ec91734_3117_1_670 P)) (@LE.le.{0} Real Real.instLE (ec91734_3117_1_952 P) (ec91734_3117_1_670 P)) ((by (try delta Real.instDivInvMonoid Real.instSub); exact (@ec91734_3117_1_10 (ec91734_3117_1_276 (ec91734_3117_1_384 (ec91734_3117_1_659 P) ec91734_3117_1_113) (ec91734_3117_1_659 P)) (ec91734_3117_1_952 P) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE _a (ec91734_3117_1_670 P)) (@sub_div.{0} Real Real.instDivisionRing (ec91734_3117_1_659 P) ec91734_3117_1_113 (ec91734_3117_1_659 P))))) (@Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec91734_3117_1_952 P) (ec91734_3117_1_670 P)) (@LE.le.{0} Real Real.instLE (ec91734_3117_1_534 (ec91734_3117_1_747 P)) (ec91734_3117_1_670 P)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec91734_3117_1_952 P) (ec91734_3117_1_670 P)) (@LE.le.{0} Real Real.instLE (ec91734_3117_1_534 (ec91734_3117_1_747 P)) (ec91734_3117_1_670 P))) (@ec91734_3117_1_10 (ec91734_3117_1_397 (ec91734_3117_1_659 P) (ec91734_3117_1_659 P)) ec91734_3117_1_415 (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec91734_3117_1_384 _a (ec91734_3117_1_747 P)) (ec91734_3117_1_670 P)) (@div_self.{0} Real ec91734_3117_1_161 (ec91734_3117_1_659 P) (ec91734_3117_1_1018 P)))) (@Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec91734_3117_1_534 (ec91734_3117_1_747 P)) (ec91734_3117_1_670 P)) (@LE.le.{0} Real Real.instLE (ec91734_3117_1_534 (ec91734_3117_1_694 P)) (ec91734_3117_1_670 P)) ((by (try delta DivisionRing.toDivInvMonoid); exact (@ec91734_3117_1_10 (ec91734_3117_1_229 (ec91734_3117_1_47 (@One.toOfNat1.{0} Real (@MulOne.toOne.{0} Real ec91734_3117_1_140))) (ec91734_3117_1_659 P)) (ec91734_3117_1_694 P) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec91734_3117_1_534 _a) (ec91734_3117_1_670 P)) (@one_div.{0} Real Real.instDivInvMonoid (ec91734_3117_1_659 P))))) (@Real.one_sub_inv_le_log_of_pos (ec91734_3117_1_659 P) (ec91734_3117_1_1013 P)))))

omit h in
theorem ec91734_3117_1_1084 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_613 (ec91734_3117_1_1054 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_613 ec91734_3117_1_72 (ec91734_3117_1_1054 P u) (ec91734_3117_1_1081 P u)

omit h in
theorem ec91734_3117_1_1085 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_3117_1_624 (Nat.add ec91734_3117_1_532 ec91734_3117_1_781) (Bool.or Bool.true Bool.true) :=
  ec91734_3117_1_634 ec91734_3117_1_532 ec91734_3117_1_781 Bool.true Bool.true (ec91734_3117_1_636 ec91734_3117_1_507 Bool.true (nat_lit 38399) (ec91734_3117_1_633 ec91734_3117_1_189 ec91734_3117_1_115 ec91734_3117_1_343 ec91734_3117_1_406 (ec91734_3117_1_729 (nat_lit 69) ec91734_3117_1_1003) (ec91734_3117_1_629 ec91734_3117_1_73 ec91734_3117_1_385 (nat_lit 100) (ec91734_3117_1_625 ec91734_3117_1_134 ec91734_3117_1_73 ec91734_3117_1_502 ec91734_3117_1_628)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec91734_3117_1_165 ec91734_3117_1_596 (Nat.add ec91734_3117_1_457 ec91734_3117_1_482) ec91734_3117_1_189 ec91734_3117_1_115 (Nat.mul (nat_lit 69) ec91734_3117_1_221) (Nat.mul (nat_lit 100) ec91734_3117_1_330) (ec91734_3117_1_652 ec91734_3117_1_113 ec91734_3117_1_221 (nat_lit 69) (ec91734_3117_1_640 (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec91734_3117_1_969)) (ec91734_3117_1_655 ec91734_3117_1_73 ec91734_3117_1_330 (nat_lit 100) (ec91734_3117_1_648 ec91734_3117_1_103 ec91734_3117_1_73 ec91734_3117_1_533 ec91734_3117_1_638)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91734_3117_1_645 ec91734_3117_1_457 ec91734_3117_1_482 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91734_3117_1_645 ec91734_3117_1_189 ec91734_3117_1_447 ec91734_3117_1_272 ec91734_3117_1_335 (ec91734_3117_1_655 ec91734_3117_1_113 ec91734_3117_1_218 (nat_lit 69) (ec91734_3117_1_648 (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec91734_3117_1_969)) (ec91734_3117_1_652 ec91734_3117_1_430 ec91734_3117_1_304 (nat_lit 100) (ec91734_3117_1_640 ec91734_3117_1_42 ec91734_3117_1_430 ec91734_3117_1_290 ec91734_3117_1_897)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91734_3117_1_645 ec91734_3117_1_461 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91734_3117_1_645 ec91734_3117_1_430 ec91734_3117_1_73 ec91734_3117_1_260 ec91734_3117_1_324 (ec91734_3117_1_648 ec91734_3117_1_42 ec91734_3117_1_430 ec91734_3117_1_290 ec91734_3117_1_897) (ec91734_3117_1_640 ec91734_3117_1_103 ec91734_3117_1_73 ec91734_3117_1_533 ec91734_3117_1_638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec91734_3117_1_634 ec91734_3117_1_518 ec91734_3117_1_609 Bool.true Bool.false (ec91734_3117_1_636 ec91734_3117_1_498 Bool.true (nat_lit 99) (ec91734_3117_1_633 ec91734_3117_1_196 ec91734_3117_1_119 ec91734_3117_1_322 ec91734_3117_1_396 (ec91734_3117_1_729 (nat_lit 61479) ec91734_3117_1_1003) (ec91734_3117_1_629 ec91734_3117_1_63 ec91734_3117_1_363 (nat_lit 6400) (ec91734_3117_1_625 ec91734_3117_1_93 ec91734_3117_1_63 ec91734_3117_1_412 ec91734_3117_1_881)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec91734_3117_1_151 ec91734_3117_1_503 (Nat.add ec91734_3117_1_496 ec91734_3117_1_497) ec91734_3117_1_196 ec91734_3117_1_119 (Nat.mul (nat_lit 61479) ec91734_3117_1_224) (Nat.mul (nat_lit 6400) ec91734_3117_1_258) (ec91734_3117_1_562 ec91734_3117_1_113 ec91734_3117_1_224 (nat_lit 61479) (ec91734_3117_1_554 (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec91734_3117_1_909)) (ec91734_3117_1_559 ec91734_3117_1_63 ec91734_3117_1_258 (nat_lit 6400) (ec91734_3117_1_558 ec91734_3117_1_46 ec91734_3117_1_63 ec91734_3117_1_288 ec91734_3117_1_823)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91734_3117_1_552 ec91734_3117_1_496 ec91734_3117_1_497 Bool.true Bool.false (ec91734_3117_1_561 ec91734_3117_1_475 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91734_3117_1_552 ec91734_3117_1_176 ec91734_3117_1_114 ec91734_3117_1_280 ec91734_3117_1_359 (ec91734_3117_1_559 ec91734_3117_1_113 ec91734_3117_1_223 (nat_lit 20493) (ec91734_3117_1_558 (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec91734_3117_1_909)) (ec91734_3117_1_562 ec91734_3117_1_76 ec91734_3117_1_323 (nat_lit 12800) (ec91734_3117_1_554 ec91734_3117_1_98 ec91734_3117_1_76 ec91734_3117_1_414 ec91734_3117_1_555)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec91734_3117_1_166 ec91734_3117_1_600 (Nat.add ec91734_3117_1_486 ec91734_3117_1_506) ec91734_3117_1_176 ec91734_3117_1_114 (Nat.mul (nat_lit 20493) ec91734_3117_1_225) (Nat.mul (nat_lit 12800) ec91734_3117_1_338) (ec91734_3117_1_657 ec91734_3117_1_113 ec91734_3117_1_225 (nat_lit 20493) (ec91734_3117_1_637 (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec91734_3117_1_970)) (ec91734_3117_1_656 ec91734_3117_1_76 ec91734_3117_1_338 (nat_lit 12800) (ec91734_3117_1_643 ec91734_3117_1_81 ec91734_3117_1_76 ec91734_3117_1_537 ec91734_3117_1_642)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91734_3117_1_641 ec91734_3117_1_486 ec91734_3117_1_506 Bool.true Bool.false (ec91734_3117_1_651 ec91734_3117_1_456 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91734_3117_1_641 ec91734_3117_1_189 ec91734_3117_1_447 ec91734_3117_1_297 ec91734_3117_1_328 (ec91734_3117_1_656 ec91734_3117_1_113 ec91734_3117_1_208 (nat_lit 69) (ec91734_3117_1_643 (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec91734_3117_1_970)) (ec91734_3117_1_657 ec91734_3117_1_430 ec91734_3117_1_292 (nat_lit 100) (ec91734_3117_1_637 ec91734_3117_1_22 ec91734_3117_1_430 ec91734_3117_1_301 ec91734_3117_1_899)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec91734_3117_1_651 ec91734_3117_1_488 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec91734_3117_1_641 ec91734_3117_1_446 ec91734_3117_1_120 ec91734_3117_1_344 ec91734_3117_1_373 (ec91734_3117_1_656 ec91734_3117_1_430 ec91734_3117_1_265 (nat_lit 594) (ec91734_3117_1_643 ec91734_3117_1_22 ec91734_3117_1_430 ec91734_3117_1_301 ec91734_3117_1_899)) (ec91734_3117_1_657 ec91734_3117_1_76 ec91734_3117_1_332 (nat_lit 256) (ec91734_3117_1_637 ec91734_3117_1_81 ec91734_3117_1_76 ec91734_3117_1_537 ec91734_3117_1_642)) ec91734_3117_1_319)))))) (ec91734_3117_1_561 ec91734_3117_1_476 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91734_3117_1_552 ec91734_3117_1_125 ec91734_3117_1_63 ec91734_3117_1_360 ec91734_3117_1_273 (ec91734_3117_1_559 ec91734_3117_1_76 ec91734_3117_1_354 (nat_lit 6) (ec91734_3117_1_558 ec91734_3117_1_98 ec91734_3117_1_76 ec91734_3117_1_414 ec91734_3117_1_555)) (ec91734_3117_1_554 ec91734_3117_1_46 ec91734_3117_1_63 ec91734_3117_1_288 ec91734_3117_1_823) ec91734_3117_1_193)))))) (ec91734_3117_1_636 ec91734_3117_1_604 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91734_3117_1_624 ec91734_3117_1_270 ec91734_3117_1_66 ec91734_3117_1_523 ec91734_3117_1_326 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec91734_3117_1_624 ec91734_3117_1_117 ec91734_3117_1_63 ec91734_3117_1_404 ec91734_3117_1_365 (ec91734_3117_1_631 ec91734_3117_1_73 ec91734_3117_1_393 (nat_lit 6) (ec91734_3117_1_626 ec91734_3117_1_134 ec91734_3117_1_73 ec91734_3117_1_502 ec91734_3117_1_628)) (ec91734_3117_1_626 ec91734_3117_1_93 ec91734_3117_1_63 ec91734_3117_1_412 ec91734_3117_1_881)) (ec91734_3117_1_625 ec91734_3117_1_24 ec91734_3117_1_66 ec91734_3117_1_266 ec91734_3117_1_963) ec91734_3117_1_306)))

omit h in
theorem ec91734_3117_1_1087 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec91734_3117_1_902 P) (ec91734_3117_1_911 P)) (ec91734_3117_1_996 P) → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec91734_3117_1_892 P) (ec91734_3117_1_847 P)) (ec91734_3117_1_996 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @ec91734_3117_1_35 (ec91734_3117_1_892 P) (ec91734_3117_1_902 P) (ec91734_3117_1_847 P) (ec91734_3117_1_911 P) (ec91734_3117_1_996 P) (@ec91734_3117_1_9 (ec91734_3117_1_802 P) (ec91734_3117_1_864 P) ec91734_3117_1_589 ec91734_3117_1_536 (ec91734_3117_1_902 P) (ec91734_3117_1_1080 P) (@ec91734_3117_1_678 ec91734_3117_1_113 ec91734_3117_1_539 ec91734_3117_1_536 ec91734_3117_1_726 (@ec91734_3117_1_18 ec91734_3117_1_113 (nat_lit 1) ec91734_3117_1_425) (@ec91734_3117_1_474 ec91734_3117_1_539 ec91734_3117_1_536 ec91734_3117_1_315 ec91734_3117_1_536 (@ec91734_3117_1_379 ec91734_3117_1_308 ec91734_3117_1_315 ec91734_3117_1_313 ec91734_3117_1_315 ec91734_3117_1_536 ec91734_3117_1_861 ec91734_3117_1_374 ec91734_3117_1_551) ec91734_3117_1_550 ec91734_3117_1_551)) (ec91734_3117_1_982 P ec91734_3117_1_313 (ec91734_3117_1_869 P))) (@ec91734_3117_1_678 (ec91734_3117_1_785 P) (ec91734_3117_1_913 P) (ec91734_3117_1_911 P) ec91734_3117_1_726 (ec91734_3117_1_1077 P) (@ec91734_3117_1_474 (ec91734_3117_1_913 P) (ec91734_3117_1_911 P) ec91734_3117_1_315 (ec91734_3117_1_911 P) (@ec91734_3117_1_888 P ec91734_3117_1_315 (ec91734_3117_1_870 P) ec91734_3117_1_315 (ec91734_3117_1_911 P) (ec91734_3117_1_979 P) ec91734_3117_1_374 (ec91734_3117_1_916 P)) (ec91734_3117_1_919 P) (ec91734_3117_1_916 P)))

omit h in
theorem ec91734_3117_1_1088 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec91734_3117_1_842 P) (ec91734_3117_1_818 P u)) (ec91734_3117_1_971 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ @ec91734_3117_1_35 (ec91734_3117_1_842 P) (ec91734_3117_1_913 P) (ec91734_3117_1_818 P u) (ec91734_3117_1_817 P u) (ec91734_3117_1_971 P u) (@ec91734_3117_1_666 (ec91734_3117_1_785 P) (ec91734_3117_1_913 P) (ec91734_3117_1_913 P) ec91734_3117_1_650 (ec91734_3117_1_1077 P) (@ec91734_3117_1_479 (ec91734_3117_1_913 P) (ec91734_3117_1_913 P) ec91734_3117_1_315 (ec91734_3117_1_913 P) (@ec91734_3117_1_371 (ec91734_3117_1_871 P) ec91734_3117_1_315 (ec91734_3117_1_871 P) ec91734_3117_1_315 (ec91734_3117_1_913 P) (ec91734_3117_1_543 (ec91734_3117_1_785 P) ec91734_3117_1_318 ec91734_3117_1_863) ec91734_3117_1_367 (ec91734_3117_1_917 P)) (ec91734_3117_1_919 P) (ec91734_3117_1_917 P))) (@ec91734_3117_1_9 ec91734_3117_1_607 ec91734_3117_1_539 (ec91734_3117_1_549 P u) (ec91734_3117_1_765 P u) (ec91734_3117_1_817 P u) (@ec91734_3117_1_666 ec91734_3117_1_357 ec91734_3117_1_539 ec91734_3117_1_539 ec91734_3117_1_650 (@ec91734_3117_1_18 ec91734_3117_1_357 (nat_lit 1) (@ec91734_3117_1_147 ec91734_3117_1_357 (nat_lit 1) ec91734_3117_1_154)) (@ec91734_3117_1_479 ec91734_3117_1_539 ec91734_3117_1_539 ec91734_3117_1_315 ec91734_3117_1_539 (@ec91734_3117_1_371 ec91734_3117_1_308 ec91734_3117_1_315 ec91734_3117_1_308 ec91734_3117_1_315 ec91734_3117_1_539 ec91734_3117_1_863 ec91734_3117_1_367 ec91734_3117_1_553) ec91734_3117_1_550 ec91734_3117_1_553)) (@ec91734_3117_1_666 (ec91734_3117_1_62 P u) (ec91734_3117_1_765 P u) (ec91734_3117_1_765 P u) ec91734_3117_1_650 (ec91734_3117_1_1030 P u) (@ec91734_3117_1_479 (ec91734_3117_1_765 P u) (ec91734_3117_1_765 P u) ec91734_3117_1_315 (ec91734_3117_1_765 P u) (@ec91734_3117_1_371 (ec91734_3117_1_630 P u) ec91734_3117_1_315 (ec91734_3117_1_630 P u) ec91734_3117_1_315 (ec91734_3117_1_765 P u) (ec91734_3117_1_543 (ec91734_3117_1_62 P u) ec91734_3117_1_318 ec91734_3117_1_863) ec91734_3117_1_367 (ec91734_3117_1_773 P u)) (ec91734_3117_1_772 P u) (ec91734_3117_1_773 P u))) (@ec91734_3117_1_376 (ec91734_3117_1_765 P u) (ec91734_3117_1_765 P u) ec91734_3117_1_308 (ec91734_3117_1_43 (ec91734_3117_1_765 P u)))) (@ec91734_3117_1_53 (ec91734_3117_1_913 P) (ec91734_3117_1_817 P u) (ec91734_3117_1_443 (ec91734_3117_1_764 P u)) (ec91734_3117_1_971 P u) (@ec91734_3117_1_56 ec91734_3117_1_308 (ec91734_3117_1_765 P u) ec91734_3117_1_244 (ec91734_3117_1_764 P u) ec91734_3117_1_875 (@ec91734_3117_1_56 (ec91734_3117_1_630 P u) ec91734_3117_1_315 (ec91734_3117_1_620 P u) ec91734_3117_1_315 (@ec91734_3117_1_33 (ec91734_3117_1_62 P u) ec91734_3117_1_318 ec91734_3117_1_308 ec91734_3117_1_244 ec91734_3117_1_875) ec91734_3117_1_54)) (@ec91734_3117_1_15 (ec91734_3117_1_913 P) (ec91734_3117_1_764 P u) (ec91734_3117_1_960 P u) ec91734_3117_1_244 (@ec91734_3117_1_376 (ec91734_3117_1_764 P u) (ec91734_3117_1_764 P u) (ec91734_3117_1_871 P) (ec91734_3117_1_43 (ec91734_3117_1_764 P u)))))

omit h in
theorem ec91734_3117_1_1089 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_3117_1_591 P) (ec91734_3117_1_679 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91734_3117_1_825 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_3117_1_520 P) (ec91734_3117_1_594 P) ((ec91734_3117_1_513 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 36) ec91734_3117_1_79 (ec91734_3117_1_590 P) ec91734_3117_1_519 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_3117_1_501 P) (nat_lit 0) ec91734_3117_1_148 (ec91734_3117_1_622 P) (ec91734_3117_1_965 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_3117_1_778 P Bool.true Bool.false (ec91734_3117_1_699 P Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_3117_1_614 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_3117_1_105 P) (nat_lit 0) ec91734_3117_1_216 (ec91734_3117_1_617 P) (ec91734_3117_1_880 P) (ec91734_3117_1_1049 P))) (ec91734_3117_1_1025 P)))) (ec91734_3117_1_946 P)) ((ec91734_3117_1_676 P).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec91734_3117_1_142 (ec91734_3117_1_848 P) (Nat.add ec91734_3117_1_283 ec91734_3117_1_602) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_3117_1_659 P) (nat_lit 0) (ec91734_3117_1_186 ec91734_3117_1_87) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91734_3117_1_865 P)) (ec91734_3117_1_857 P ec91734_3117_1_87 (ec91734_3117_1_659 P) (ec91734_3117_1_688 P) (ec91734_3117_1_862 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_3117_1_867 P ec91734_3117_1_283 ec91734_3117_1_602 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_3117_1_865 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_3117_1_113 (nat_lit 0) ec91734_3117_1_226 (ec91734_3117_1_866 P) (ec91734_3117_1_858 P (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec91734_3117_1_1022 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec91734_3117_1_867 P ec91734_3117_1_352 ec91734_3117_1_524 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_3117_1_865 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_3117_1_594 P) (nat_lit 0) ec91734_3117_1_267 (ec91734_3117_1_866 P) (ec91734_3117_1_858 P ec91734_3117_1_23 (ec91734_3117_1_594 P) ec91734_3117_1_289 (ec91734_3117_1_1006 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_3117_1_520 P) (ec91734_3117_1_594 P) ((ec91734_3117_1_513 P).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 36) ec91734_3117_1_79 (ec91734_3117_1_590 P) ec91734_3117_1_519 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_3117_1_501 P) (nat_lit 0) ec91734_3117_1_148 (ec91734_3117_1_622 P) (ec91734_3117_1_965 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec91734_3117_1_778 P Bool.false Bool.false (ec91734_3117_1_699 P Bool.false (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_3117_1_614 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_3117_1_105 P) (nat_lit 0) ec91734_3117_1_216 (ec91734_3117_1_617 P) (ec91734_3117_1_880 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)).1)) (ec91734_3117_1_1025 P)))) (ec91734_3117_1_946 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_3117_1_865 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_3117_1_113 (ec91734_3117_1_594 P)) (ec91734_3117_1_659 P) ec91734_3117_1_421 ec91734_3117_1_329 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec91734_3117_1_865 P) ec91734_3117_1_113 (ec91734_3117_1_594 P) ec91734_3117_1_206 ec91734_3117_1_300 (ec91734_3117_1_857 P (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec91734_3117_1_1022 P)) (ec91734_3117_1_857 P ec91734_3117_1_23 (ec91734_3117_1_594 P) ec91734_3117_1_289 (ec91734_3117_1_1006 P))) (ec91734_3117_1_858 P ec91734_3117_1_87 (ec91734_3117_1_659 P) (ec91734_3117_1_688 P) (ec91734_3117_1_862 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule ec91734_3117_1_113 (ec91734_3117_1_591 P)))))))

omit h in
theorem ec91734_3117_1_1090 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_3117_1_591 P) (ec91734_3117_1_679 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_3117_1_591 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_3117_1_679 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91734_3117_1_825 P).2.2.2.2.2.2.2.2.2.2.1 (ec91734_3117_1_1089 P)

omit h in
theorem ec91734_3117_1_1091 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec91734_3117_1_837 P) (ec91734_3117_1_675 P) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_3117_1_675 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_3117_1_837 P) (ec91734_3117_1_675 P) (ec91734_3117_1_1089 P)

omit h in
theorem ec91734_3117_1_1092 :
    @LT.lt.{0} Real Real.instLT ec91734_3117_1_174 ec91734_3117_1_130 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec91734_3117_1_233 ec91734_3117_1_583 (Nat.add ec91734_3117_1_532 ec91734_3117_1_781) ec91734_3117_1_174 ec91734_3117_1_130 (Nat.mul (nat_lit 3519) ec91734_3117_1_259) (Nat.mul (nat_lit 256) ec91734_3117_1_334) (ec91734_3117_1_629 ec91734_3117_1_113 ec91734_3117_1_259 (nat_lit 3519) (ec91734_3117_1_625 (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec91734_3117_1_990)) (ec91734_3117_1_631 ec91734_3117_1_66 ec91734_3117_1_334 (nat_lit 256) (ec91734_3117_1_626 ec91734_3117_1_24 ec91734_3117_1_66 ec91734_3117_1_266 ec91734_3117_1_963)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) ec91734_3117_1_1085

omit h in
theorem ec91734_3117_1_1093 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_608 (ec91734_3117_1_1053 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_608 ec91734_3117_1_63 (ec91734_3117_1_1053 P u) (ec91734_3117_1_1084 P u)

omit h in
theorem ec91734_3117_1_1094 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) ec91734_3117_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_608) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_608 ec91734_3117_1_63 (ec91734_3117_1_1053 P u) (ec91734_3117_1_1084 P u)

omit h in
theorem ec91734_3117_1_1095 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_3117_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_608) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_608 ec91734_3117_1_63 (ec91734_3117_1_1053 P u) (ec91734_3117_1_1084 P u)

omit h in
theorem ec91734_3117_1_1096 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_536 (ec91734_3117_1_971 P u)) (ec91734_3117_1_972 P u) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_566 (ec91734_3117_1_968 P u)) (ec91734_3117_1_972 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ @ec91734_3117_1_34 ec91734_3117_1_566 ec91734_3117_1_536 (ec91734_3117_1_968 P u) (ec91734_3117_1_971 P u) (ec91734_3117_1_972 P u) (@ec91734_3117_1_18 ec91734_3117_1_566 (nat_lit 10000) (@ec91734_3117_1_147 ec91734_3117_1_566 (nat_lit 10000) ec91734_3117_1_389)) (ec91734_3117_1_1088 P u)

omit h in
theorem ec91734_3117_1_1097 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_3117_1_681 (Nat.add ec91734_3117_1_277 ec91734_3117_1_348) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91734_3117_1_681 ec91734_3117_1_174 ec91734_3117_1_130 ec91734_3117_1_277 ec91734_3117_1_348 (ec91734_3117_1_692 ec91734_3117_1_113 ec91734_3117_1_237 (nat_lit 3519) (ec91734_3117_1_683 (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec91734_3117_1_973)) (ec91734_3117_1_691 ec91734_3117_1_66 ec91734_3117_1_299 (nat_lit 256) (ec91734_3117_1_687 ec91734_3117_1_49 ec91734_3117_1_66 ec91734_3117_1_286 ec91734_3117_1_924)) ec91734_3117_1_1092

omit h in
theorem ec91734_3117_1_1098 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_3117_1_681 ec91734_3117_1_483 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_3117_1_681 (Nat.add ec91734_3117_1_459 ec91734_3117_1_483) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91734_3117_1_681 ec91734_3117_1_459 ec91734_3117_1_483 Bool.true Bool.false ec91734_3117_1_1097

omit h in
theorem ec91734_3117_1_1099 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_3117_1_681 (Nat.add ec91734_3117_1_459 ec91734_3117_1_483) (Bool.or Bool.true Bool.false) :=
  ec91734_3117_1_1098 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91734_3117_1_681 ec91734_3117_1_462 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91734_3117_1_681 ec91734_3117_1_66 ec91734_3117_1_471 ec91734_3117_1_253 ec91734_3117_1_333 (ec91734_3117_1_683 ec91734_3117_1_49 ec91734_3117_1_66 ec91734_3117_1_286 ec91734_3117_1_924) (ec91734_3117_1_687 ec91734_3117_1_86 ec91734_3117_1_471 ec91734_3117_1_413 ec91734_3117_1_690) ec91734_3117_1_611))

omit h in
theorem ec91734_3117_1_1100 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec91734_3117_1_892 P) (ec91734_3117_1_847 P)) (ec91734_3117_1_996 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_1087 P (@ec91734_3117_1_53 (ec91734_3117_1_902 P) (ec91734_3117_1_911 P) (ec91734_3117_1_904 P) (ec91734_3117_1_996 P) (@ec91734_3117_1_56 (ec91734_3117_1_870 P) ec91734_3117_1_315 (ec91734_3117_1_868 P) ec91734_3117_1_315 (@ec91734_3117_1_33 (ec91734_3117_1_785 P) ec91734_3117_1_318 ec91734_3117_1_313 ec91734_3117_1_250 (@Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec91734_3117_1_420 ec91734_3117_1_313) (Int.negOfNat (nat_lit 10000)) ec91734_3117_1_124 (@ec91734_3117_1_481 ec91734_3117_1_313 (Int.ofNat (nat_lit 10000)) (Int.negOfNat (nat_lit 10000)) ec91734_3117_1_445 ec91734_3117_1_509 ec91734_3117_1_71))) ec91734_3117_1_54) (@ec91734_3117_1_50 (ec91734_3117_1_864 P) (ec91734_3117_1_904 P) (ec91734_3117_1_983 P) ec91734_3117_1_313 (ec91734_3117_1_982 P (ec91734_3117_1_868 P) (ec91734_3117_1_869 P))))

omit h in
theorem ec91734_3117_1_1101 :
    @LT.lt.{0} Real Real.instLT ec91734_3117_1_174 ec91734_3117_1_491 :=
  ec91734_3117_1_201 ec91734_3117_1_621 (Nat.add ec91734_3117_1_459 ec91734_3117_1_483) ec91734_3117_1_174 ec91734_3117_1_491 ec91734_3117_1_274 (Nat.mul (nat_lit 256) ec91734_3117_1_341) (ec91734_3117_1_691 ec91734_3117_1_113 ec91734_3117_1_236 (nat_lit 3519) (ec91734_3117_1_687 (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec91734_3117_1_973)) (ec91734_3117_1_692 ec91734_3117_1_471 ec91734_3117_1_341 (nat_lit 256) (ec91734_3117_1_683 ec91734_3117_1_86 ec91734_3117_1_471 ec91734_3117_1_413 ec91734_3117_1_690)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec91734_3117_1_1099

omit h in
theorem ec91734_3117_1_1102 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_702 P) (Nat.add ec91734_3117_1_277 ec91734_3117_1_378) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_3117_1_702 P) ec91734_3117_1_174 ec91734_3117_1_491 ec91734_3117_1_277 ec91734_3117_1_378 (ec91734_3117_1_713 P ec91734_3117_1_113 ec91734_3117_1_237 (nat_lit 3519) (ec91734_3117_1_708 P (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec91734_3117_1_977 P))) (ec91734_3117_1_709 P ec91734_3117_1_471 ec91734_3117_1_333 (nat_lit 256) (ec91734_3117_1_707 P ec91734_3117_1_86 ec91734_3117_1_471 (ec91734_3117_1_442 P) (ec91734_3117_1_701 P))) ec91734_3117_1_1101

omit h in
theorem ec91734_3117_1_1103 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_702 P) ec91734_3117_1_484 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_702 P) (Nat.add ec91734_3117_1_473 ec91734_3117_1_484) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_3117_1_702 P) ec91734_3117_1_473 ec91734_3117_1_484 Bool.true Bool.false (ec91734_3117_1_1102 P)

omit h in
theorem ec91734_3117_1_1104 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) ec91734_3117_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_603) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_603 ec91734_3117_1_64 (ec91734_3117_1_1052 P u) (ec91734_3117_1_1093 P u)

omit h in
theorem ec91734_3117_1_1105 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_603 (ec91734_3117_1_1052 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_603 ec91734_3117_1_64 (ec91734_3117_1_1052 P u) (ec91734_3117_1_1093 P u)

omit h in
theorem ec91734_3117_1_1106 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_3117_1_64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_603) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_603 ec91734_3117_1_64 (ec91734_3117_1_1052 P u) (ec91734_3117_1_1093 P u)

omit h in
theorem ec91734_3117_1_1107 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec91734_3117_1_566 (ec91734_3117_1_968 P u)) (ec91734_3117_1_972 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1096 P u (@ec91734_3117_1_474 (ec91734_3117_1_971 P u) (ec91734_3117_1_972 P u) ec91734_3117_1_315 (ec91734_3117_1_972 P u) (@ec91734_3117_1_379 ec91734_3117_1_244 (ec91734_3117_1_960 P u) ec91734_3117_1_250 (ec91734_3117_1_961 P u) (ec91734_3117_1_972 P u) ec91734_3117_1_914 (@ec91734_3117_1_888 P (ec91734_3117_1_764 P u) (ec91734_3117_1_870 P) (ec91734_3117_1_761 P u) (ec91734_3117_1_961 P u) (ec91734_3117_1_979 P) (@ec91734_3117_1_379 (ec91734_3117_1_620 P u) ec91734_3117_1_315 (ec91734_3117_1_619 P u) ec91734_3117_1_315 (ec91734_3117_1_761 P u) (@ec91734_3117_1_364 ec91734_3117_1_244 ec91734_3117_1_250 (ec91734_3117_1_62 P u) ec91734_3117_1_318 ec91734_3117_1_914) ec91734_3117_1_374 (ec91734_3117_1_11 (ec91734_3117_1_761 P u))) (@ec91734_3117_1_376 (ec91734_3117_1_761 P u) (ec91734_3117_1_761 P u) (ec91734_3117_1_870 P) (ec91734_3117_1_43 (ec91734_3117_1_761 P u)))) (@ec91734_3117_1_376 (ec91734_3117_1_961 P u) (ec91734_3117_1_961 P u) ec91734_3117_1_250 (ec91734_3117_1_43 (ec91734_3117_1_961 P u)))) (ec91734_3117_1_38 (ec91734_3117_1_971 P u)) (ec91734_3117_1_11 (ec91734_3117_1_972 P u)))

omit h in
theorem ec91734_3117_1_1109 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_702 P) (Nat.add ec91734_3117_1_473 ec91734_3117_1_484) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_1103 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_3117_1_702 P) ec91734_3117_1_455 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_3117_1_702 P) ec91734_3117_1_471 (ec91734_3117_1_136 P) ec91734_3117_1_341 ec91734_3117_1_299 (ec91734_3117_1_708 P ec91734_3117_1_86 ec91734_3117_1_471 (ec91734_3117_1_442 P) (ec91734_3117_1_701 P)) (ec91734_3117_1_707 P ec91734_3117_1_49 (ec91734_3117_1_136 P) ec91734_3117_1_286 (ec91734_3117_1_932 P)) (ec91734_3117_1_1050 P)))

omit h in
theorem ec91734_3117_1_1111 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_3117_1_837 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_3117_1_675 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91734_3117_1_837 P) (ec91734_3117_1_675 P) (ec91734_3117_1_1083 P) (ec91734_3117_1_1089 P)

omit h in
theorem ec91734_3117_1_1112 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_3117_1_675 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_1091 P (ec91734_3117_1_1083 P)

omit h in
theorem ec91734_3117_1_1115 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_3117_1_786 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_3117_1_670 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 10000))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec91734_3117_1_786 P) (ec91734_3117_1_670 P) Bool.false (nat_lit 1) (nat_lit 10000) (ec91734_3117_1_828 P) (@Eq.refl.{1} Bool Bool.true)).1 (ec91734_3117_1_1112 P)

omit h in
theorem ec91734_3117_1_1116 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_3117_1_174 (ec91734_3117_1_199 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_201 (ec91734_3117_1_647 P) ec91734_3117_1_635 ec91734_3117_1_174 (ec91734_3117_1_199 P) ec91734_3117_1_274 ec91734_3117_1_349 (ec91734_3117_1_709 P ec91734_3117_1_113 ec91734_3117_1_236 (nat_lit 3519) (ec91734_3117_1_707 P (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec91734_3117_1_977 P))) (ec91734_3117_1_713 P (ec91734_3117_1_136 P) ec91734_3117_1_253 (nat_lit 256) (ec91734_3117_1_708 P ec91734_3117_1_49 (ec91734_3117_1_136 P) ec91734_3117_1_286 (ec91734_3117_1_932 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_3117_1_1109 P)

omit h in
theorem ec91734_3117_1_1117 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_3117_1_74) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_592) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_592 ec91734_3117_1_74 (ec91734_3117_1_1048 P u) (ec91734_3117_1_1105 P u)

omit h in
theorem ec91734_3117_1_1118 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) ec91734_3117_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_592) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_592 ec91734_3117_1_74 (ec91734_3117_1_1048 P u) (ec91734_3117_1_1105 P u)

omit h in
theorem ec91734_3117_1_1119 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_592 (ec91734_3117_1_1048 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_592 ec91734_3117_1_74 (ec91734_3117_1_1048 P u) (ec91734_3117_1_1105 P u)

omit h in
theorem ec91734_3117_1_1120 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_3117_1_987 P) (ec91734_3117_1_996 P) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec91734_3117_1_972 P u) (ec91734_3117_1_996 P)) (ec91734_3117_1_943 P u) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec91734_3117_1_986 P u) (ec91734_3117_1_987 P)) (ec91734_3117_1_943 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ @ec91734_3117_1_9 (ec91734_3117_1_986 P u) (ec91734_3117_1_972 P u) (ec91734_3117_1_987 P) (ec91734_3117_1_996 P) (ec91734_3117_1_943 P u) (ec91734_3117_1_1107 P u)

omit h in
theorem ec91734_3117_1_1121 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_908 P) (Nat.add (nat_lit 0) ec91734_3117_1_202) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_3117_1_908 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_3117_1_675 P) (nat_lit 0) ec91734_3117_1_202 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_3117_1_908 P)) (ec91734_3117_1_907 P ec91734_3117_1_19 (ec91734_3117_1_675 P) (ec91734_3117_1_795 P) (ec91734_3117_1_910 P)) (ec91734_3117_1_1112 P)

omit h in
theorem ec91734_3117_1_1122 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_908 P) ec91734_3117_1_403 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_908 P) (Nat.add ec91734_3117_1_262 ec91734_3117_1_403) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_3117_1_908 P) ec91734_3117_1_262 ec91734_3117_1_403 Bool.true Bool.false (ec91734_3117_1_1121 P)

omit h in
theorem ec91734_3117_1_1123 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_578 P) (Nat.add ec91734_3117_1_277 ec91734_3117_1_378) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_3117_1_578 P) ec91734_3117_1_174 (ec91734_3117_1_199 P) ec91734_3117_1_277 ec91734_3117_1_378 (ec91734_3117_1_586 P ec91734_3117_1_113 ec91734_3117_1_237 (nat_lit 3519) (ec91734_3117_1_574 P (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec91734_3117_1_929 P))) (ec91734_3117_1_585 P (ec91734_3117_1_136 P) ec91734_3117_1_333 (nat_lit 256) (ec91734_3117_1_581 P ec91734_3117_1_86 (ec91734_3117_1_136 P) (ec91734_3117_1_423 P) (ec91734_3117_1_575 P))) (ec91734_3117_1_1116 P)

omit h in
theorem ec91734_3117_1_1124 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_578 P) ec91734_3117_1_484 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_578 P) (Nat.add ec91734_3117_1_473 ec91734_3117_1_484) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_3117_1_578 P) ec91734_3117_1_473 ec91734_3117_1_484 Bool.true Bool.false (ec91734_3117_1_1123 P)

omit h in
theorem ec91734_3117_1_1127 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_578 P) (Nat.add ec91734_3117_1_473 ec91734_3117_1_484) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_1124 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_3117_1_578 P) ec91734_3117_1_455 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_3117_1_578 P) (ec91734_3117_1_136 P) (ec91734_3117_1_107 P) ec91734_3117_1_341 ec91734_3117_1_299 (ec91734_3117_1_574 P ec91734_3117_1_86 (ec91734_3117_1_136 P) (ec91734_3117_1_423 P) (ec91734_3117_1_575 P)) (ec91734_3117_1_581 P ec91734_3117_1_49 (ec91734_3117_1_107 P) ec91734_3117_1_286 (ec91734_3117_1_840 P)) (ec91734_3117_1_1051 P)))

omit h in
theorem ec91734_3117_1_1128 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_908 P) (Nat.add ec91734_3117_1_262 ec91734_3117_1_403) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_1122 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_3117_1_908 P) (ec91734_3117_1_675 P) (ec91734_3117_1_789 P) ec91734_3117_1_235 ec91734_3117_1_239 (ec91734_3117_1_912 P ec91734_3117_1_19 (ec91734_3117_1_675 P) (ec91734_3117_1_795 P) (ec91734_3117_1_910 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_3117_1_908 P) (ec91734_3117_1_786 P) ec91734_3117_1_163 (nat_lit 10000) (ec91734_3117_1_907 P (nat_lit 1) (ec91734_3117_1_786 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) (ec91734_3117_1_1015 P))) (ec91734_3117_1_974 P))

omit h in
theorem ec91734_3117_1_1131 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_3117_1_174 (ec91734_3117_1_144 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_201 (ec91734_3117_1_526 P) ec91734_3117_1_635 ec91734_3117_1_174 (ec91734_3117_1_144 P) ec91734_3117_1_274 ec91734_3117_1_349 (ec91734_3117_1_585 P ec91734_3117_1_113 ec91734_3117_1_236 (nat_lit 3519) (ec91734_3117_1_581 P (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec91734_3117_1_929 P))) (ec91734_3117_1_586 P (ec91734_3117_1_107 P) ec91734_3117_1_253 (nat_lit 256) (ec91734_3117_1_574 P ec91734_3117_1_49 (ec91734_3117_1_107 P) ec91734_3117_1_286 (ec91734_3117_1_840 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_3117_1_1127 P)

omit h in
theorem ec91734_3117_1_1132 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_588 (ec91734_3117_1_1046 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_588 ec91734_3117_1_66 (ec91734_3117_1_1046 P u) (ec91734_3117_1_1119 P u)

omit h in
theorem ec91734_3117_1_1133 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_3117_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_588) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_588 ec91734_3117_1_66 (ec91734_3117_1_1046 P u) (ec91734_3117_1_1119 P u)

omit h in
theorem ec91734_3117_1_1134 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) ec91734_3117_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_588) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_588 ec91734_3117_1_66 (ec91734_3117_1_1046 P u) (ec91734_3117_1_1119 P u)

omit h in
theorem ec91734_3117_1_1135 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_3117_1_786 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec91734_3117_1_91 (ec91734_3117_1_898 P) (Nat.add ec91734_3117_1_262 ec91734_3117_1_403) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_3117_1_786 P) (nat_lit 0) (ec91734_3117_1_133 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91734_3117_1_908 P)) (ec91734_3117_1_912 P (nat_lit 1) (ec91734_3117_1_786 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) (ec91734_3117_1_1015 P)) (nat_lit 9999) (@Eq.refl.{1} Bool Bool.true) (ec91734_3117_1_1128 P)

omit h in
theorem ec91734_3117_1_1136 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_3117_1_786 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_3117_1_786 P) (ec91734_3117_1_1135 P)

omit h in
theorem ec91734_3117_1_1137 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (ec91734_3117_1_786 P) (ec91734_3117_1_62 P u) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_3117_1_62 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_3117_1_786 P) (ec91734_3117_1_62 P u) (ec91734_3117_1_1136 P)

omit h in
theorem ec91734_3117_1_1138 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_663 P) (Nat.add ec91734_3117_1_278 ec91734_3117_1_345) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_3117_1_663 P) ec91734_3117_1_174 (ec91734_3117_1_144 P) ec91734_3117_1_278 ec91734_3117_1_345 (ec91734_3117_1_667 P ec91734_3117_1_113 ec91734_3117_1_211 (nat_lit 3519) (ec91734_3117_1_658 P (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3474024)) (ec91734_3117_1_966 P))) (ec91734_3117_1_668 P (ec91734_3117_1_107 P) ec91734_3117_1_261 (nat_lit 256) (ec91734_3117_1_664 P ec91734_3117_1_45 (ec91734_3117_1_107 P) ec91734_3117_1_268 (ec91734_3117_1_905 P))) (ec91734_3117_1_1131 P)

omit h in
theorem ec91734_3117_1_1139 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_663 P) (Nat.mul (Nat.succ (nat_lit 229)) ec91734_3117_1_460) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_669 P ec91734_3117_1_460 Bool.true (nat_lit 229) (ec91734_3117_1_1138 P)

omit h in
theorem ec91734_3117_1_1140 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_663 P) ec91734_3117_1_493 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_663 P) (Nat.add ec91734_3117_1_485 ec91734_3117_1_493) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_3117_1_663 P) ec91734_3117_1_485 ec91734_3117_1_493 Bool.true Bool.false (ec91734_3117_1_1139 P)

omit h in
theorem ec91734_3117_1_1142 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_663 P) (Nat.add ec91734_3117_1_485 ec91734_3117_1_493) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_1140 P (ec91734_3117_1_669 P ec91734_3117_1_478 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_3117_1_663 P) (ec91734_3117_1_156 P) (ec91734_3117_1_434 P) ec91734_3117_1_351 ec91734_3117_1_321 (ec91734_3117_1_667 P (ec91734_3117_1_107 P) ec91734_3117_1_287 (nat_lit 230) (ec91734_3117_1_658 P ec91734_3117_1_45 (ec91734_3117_1_107 P) ec91734_3117_1_268 (ec91734_3117_1_905 P))) (ec91734_3117_1_664 P ec91734_3117_1_92 (ec91734_3117_1_434 P) (ec91734_3117_1_422 P) (ec91734_3117_1_660 P)) (ec91734_3117_1_358 P)))

omit h in
theorem ec91734_3117_1_1144 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_3117_1_180 (ec91734_3117_1_453 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3474024) ec91734_3117_1_141 (ec91734_3117_1_606 P) (Nat.add ec91734_3117_1_485 ec91734_3117_1_493) ec91734_3117_1_180 (ec91734_3117_1_453 P) (Nat.mul (nat_lit 404685) ec91734_3117_1_204) (Nat.mul (nat_lit 128) ec91734_3117_1_353) (ec91734_3117_1_668 P ec91734_3117_1_113 ec91734_3117_1_204 (nat_lit 404685) (ec91734_3117_1_664 P (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3474024)) (ec91734_3117_1_966 P))) (ec91734_3117_1_667 P (ec91734_3117_1_434 P) ec91734_3117_1_353 (nat_lit 128) (ec91734_3117_1_658 P ec91734_3117_1_92 (ec91734_3117_1_434 P) (ec91734_3117_1_422 P) (ec91734_3117_1_660 P))) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (ec91734_3117_1_1142 P)

omit h in
theorem ec91734_3117_1_1145 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_570 (ec91734_3117_1_1043 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_570 (ec91734_3117_1_792 P) (ec91734_3117_1_1043 P u) (ec91734_3117_1_1132 P u)

omit h in
theorem ec91734_3117_1_1146 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_792 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_570) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_570 (ec91734_3117_1_792 P) (ec91734_3117_1_1043 P u) (ec91734_3117_1_1132 P u)

omit h in
theorem ec91734_3117_1_1147 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (ec91734_3117_1_792 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_570) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_570 (ec91734_3117_1_792 P) (ec91734_3117_1_1043 P u) (ec91734_3117_1_1132 P u)

omit h in
theorem ec91734_3117_1_1148 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_731 P) (Nat.add ec91734_3117_1_294 ec91734_3117_1_366) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_745 P ec91734_3117_1_180 (ec91734_3117_1_453 P) ec91734_3117_1_294 ec91734_3117_1_366 (ec91734_3117_1_738 P ec91734_3117_1_113 ec91734_3117_1_231 (nat_lit 404685) (ec91734_3117_1_734 P (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 106119299584)) (ec91734_3117_1_998 P))) (ec91734_3117_1_740 P (ec91734_3117_1_434 P) ec91734_3117_1_342 (nat_lit 128) (ec91734_3117_1_730 P ec91734_3117_1_89 (ec91734_3117_1_434 P) (ec91734_3117_1_530 P) (ec91734_3117_1_732 P))) (ec91734_3117_1_1144 P)

omit h in
theorem ec91734_3117_1_1150 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_731 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec91734_3117_1_477) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_736 P ec91734_3117_1_477 Bool.true (nat_lit 65535) (ec91734_3117_1_1148 P)

omit h in
theorem ec91734_3117_1_1151 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_731 P) ec91734_3117_1_564 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_731 P) (Nat.add ec91734_3117_1_495 ec91734_3117_1_564) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_3117_1_731 P) ec91734_3117_1_495 ec91734_3117_1_564 Bool.true Bool.true (ec91734_3117_1_1150 P)

omit h in
theorem ec91734_3117_1_1153 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_731 P) (Nat.add ec91734_3117_1_495 ec91734_3117_1_564) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_1151 P (ec91734_3117_1_736 P ec91734_3117_1_545 Bool.true (nat_lit 127) (ec91734_3117_1_745 P (ec91734_3117_1_450 P) (ec91734_3117_1_490 P) ec91734_3117_1_369 ec91734_3117_1_441 (ec91734_3117_1_738 P (ec91734_3117_1_434 P) ec91734_3117_1_339 (nat_lit 65536) (ec91734_3117_1_734 P ec91734_3117_1_89 (ec91734_3117_1_434 P) (ec91734_3117_1_530 P) (ec91734_3117_1_732 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_3117_1_731 P) (ec91734_3117_1_416 P) ec91734_3117_1_175 ec91734_3117_1_303 ec91734_3117_1_305 (ec91734_3117_1_730 P ec91734_3117_1_37 (ec91734_3117_1_416 P) ec91734_3117_1_264 (ec91734_3117_1_945 P)) (ec91734_3117_1_788 P (nat_lit 1048576) (ec91734_3117_1_1005 P))) (ec91734_3117_1_521 P)))

omit h in
theorem ec91734_3117_1_1154 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_563 (ec91734_3117_1_1042 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_563 (ec91734_3117_1_680 P) (ec91734_3117_1_1042 P u) (ec91734_3117_1_1145 P u)

omit h in
theorem ec91734_3117_1_1155 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_680 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_563) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_563 (ec91734_3117_1_680 P) (ec91734_3117_1_1042 P u) (ec91734_3117_1_1145 P u)

omit h in
theorem ec91734_3117_1_1156 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (ec91734_3117_1_680 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_563) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_563 (ec91734_3117_1_680 P) (ec91734_3117_1_1042 P u) (ec91734_3117_1_1145 P u)

omit h in
theorem ec91734_3117_1_1157 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_3117_1_171 (ec91734_3117_1_416 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 106119299584) ec91734_3117_1_149 (ec91734_3117_1_697 P) (Nat.add ec91734_3117_1_495 ec91734_3117_1_564) ec91734_3117_1_171 (ec91734_3117_1_416 P) (Nat.mul (nat_lit 206150144) ec91734_3117_1_242) (ec91734_3117_1_197 ec91734_3117_1_37) (ec91734_3117_1_788 P (nat_lit 206150144) (ec91734_3117_1_1005 P)) (ec91734_3117_1_734 P ec91734_3117_1_37 (ec91734_3117_1_416 P) ec91734_3117_1_264 (ec91734_3117_1_945 P)) (nat_lit 127) (@Eq.refl.{1} Bool Bool.true) (ec91734_3117_1_1153 P)

omit h in
theorem ec91734_3117_1_1158 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_744 P) (Nat.add ec91734_3117_1_256 ec91734_3117_1_327) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_3117_1_744 P) ec91734_3117_1_171 (ec91734_3117_1_416 P) ec91734_3117_1_256 ec91734_3117_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_3117_1_744 P) ec91734_3117_1_113 ec91734_3117_1_203 (nat_lit 206150144) (ec91734_3117_1_742 P (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 824600584)) (ec91734_3117_1_999 P))) (ec91734_3117_1_743 P ec91734_3117_1_96 (ec91734_3117_1_416 P) (ec91734_3117_1_548 P) (ec91734_3117_1_746 P)) (ec91734_3117_1_1157 P)

omit h in
theorem ec91734_3117_1_1159 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_744 P) ec91734_3117_1_465 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_744 P) (Nat.add ec91734_3117_1_467 ec91734_3117_1_465) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_3117_1_744 P) ec91734_3117_1_467 ec91734_3117_1_465 Bool.true Bool.false (ec91734_3117_1_1158 P)

omit h in
theorem ec91734_3117_1_1161 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_744 P) (Nat.add ec91734_3117_1_467 ec91734_3117_1_465) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_3117_1_1159 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_3117_1_744 P) (ec91734_3117_1_436 P) (ec91734_3117_1_429 P) ec91734_3117_1_295 ec91734_3117_1_337 (ec91734_3117_1_742 P ec91734_3117_1_12 (ec91734_3117_1_436 P) ec91734_3117_1_254 (ec91734_3117_1_948 P)) (ec91734_3117_1_742 P ec91734_3117_1_96 (ec91734_3117_1_416 P) (ec91734_3117_1_548 P) (ec91734_3117_1_746 P)) (ec91734_3117_1_424 P))

omit h in
theorem ec91734_3117_1_1162 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_542 (ec91734_3117_1_1041 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_542 (ec91734_3117_1_94 P u) (ec91734_3117_1_1041 P u) (ec91734_3117_1_1154 P u)

omit h in
theorem ec91734_3117_1_1163 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_94 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_542) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_542 (ec91734_3117_1_94 P u) (ec91734_3117_1_1041 P u) (ec91734_3117_1_1154 P u)

omit h in
theorem ec91734_3117_1_1164 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (ec91734_3117_1_94 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_542) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_542 (ec91734_3117_1_94 P u) (ec91734_3117_1_1041 P u) (ec91734_3117_1_1154 P u)

omit h in
theorem ec91734_3117_1_1165 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91734_3117_1_436 P) ec91734_3117_1_209 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 824600584) ec91734_3117_1_155 (ec91734_3117_1_706 P) (Nat.add ec91734_3117_1_467 ec91734_3117_1_465) (ec91734_3117_1_436 P) ec91734_3117_1_209 (ec91734_3117_1_179 ec91734_3117_1_12) ec91734_3117_1_285 (ec91734_3117_1_743 P ec91734_3117_1_12 (ec91734_3117_1_436 P) ec91734_3117_1_254 (ec91734_3117_1_948 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec91734_3117_1_744 P) ec91734_3117_1_171 ec91734_3117_1_285 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_3117_1_744 P) ec91734_3117_1_113 ec91734_3117_1_215 (nat_lit 206150144) (ec91734_3117_1_743 P (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 824600584)) (ec91734_3117_1_999 P)))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_3117_1_1161 P)

omit h in
theorem ec91734_3117_1_1166 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91734_3117_1_469 P) ec91734_3117_1_209 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS (ec91734_3117_1_469 P) (ec91734_3117_1_436 P) ec91734_3117_1_209 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec91734_3117_1_469 P) (ec91734_3117_1_436 P) (ec91734_3117_1_454 P)) (ec91734_3117_1_1165 P)

omit h in
theorem ec91734_3117_1_1167 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec91734_3117_1_972 P u) (ec91734_3117_1_996 P)) (ec91734_3117_1_943 P u) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec91734_3117_1_986 P u) (ec91734_3117_1_987 P)) (ec91734_3117_1_943 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1120 P u (ec91734_3117_1_1100 P)

omit h in
theorem ec91734_3117_1_1169 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_535 (ec91734_3117_1_1039 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_535 ec91734_3117_1_471 (ec91734_3117_1_1039 P u) (ec91734_3117_1_1162 P u)

omit h in
theorem ec91734_3117_1_1170 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_3117_1_471) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_535) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_535 ec91734_3117_1_471 (ec91734_3117_1_1039 P u) (ec91734_3117_1_1162 P u)

omit h in
theorem ec91734_3117_1_1171 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) ec91734_3117_1_471 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_535) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_535 ec91734_3117_1_471 (ec91734_3117_1_1039 P u) (ec91734_3117_1_1162 P u)

omit h in
theorem ec91734_3117_1_1172 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec91734_3117_1_986 P u) (ec91734_3117_1_987 P)) (ec91734_3117_1_943 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1167 P u (@ec91734_3117_1_32 ec91734_3117_1_250 (ec91734_3117_1_961 P u) ec91734_3117_1_313 (ec91734_3117_1_983 P) (ec91734_3117_1_943 P u) ec91734_3117_1_889 (@ec91734_3117_1_32 (ec91734_3117_1_870 P) (ec91734_3117_1_761 P u) (ec91734_3117_1_868 P) (ec91734_3117_1_864 P) (ec91734_3117_1_943 P u) (@ec91734_3117_1_55 ec91734_3117_1_313 ec91734_3117_1_250 (ec91734_3117_1_785 P) ec91734_3117_1_318 (@ec91734_3117_1_170 (ec91734_3117_1_458 ec91734_3117_1_250) (nat_lit 0) (@ec91734_3117_1_427 ec91734_3117_1_313 ec91734_3117_1_250 (Int.ofNat (nat_lit 10000)) (Int.negOfNat (nat_lit 10000)) (Int.ofNat (nat_lit 0)) ec91734_3117_1_383 ec91734_3117_1_509 ec91734_3117_1_246 ec91734_3117_1_68))) (@ec91734_3117_1_376 (ec91734_3117_1_864 P) (ec91734_3117_1_864 P) (ec91734_3117_1_619 P u) (ec91734_3117_1_43 (ec91734_3117_1_864 P)))))

omit h in
theorem ec91734_3117_1_1174 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_3117_1_891 P u) (ec91734_3117_1_940 P u) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec91734_3117_1_943 P u) (ec91734_3117_1_940 P u)) ec91734_3117_1_315 → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec91734_3117_1_1024 P u) (ec91734_3117_1_891 P u)) ec91734_3117_1_315 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ @ec91734_3117_1_9 (ec91734_3117_1_1024 P u) (ec91734_3117_1_943 P u) (ec91734_3117_1_891 P u) (ec91734_3117_1_940 P u) ec91734_3117_1_315 (ec91734_3117_1_1172 P u)

omit h in
theorem ec91734_3117_1_1175 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) ec91734_3117_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_522) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_522 ec91734_3117_1_73 (ec91734_3117_1_1038 P u) (ec91734_3117_1_1169 P u)

omit h in
theorem ec91734_3117_1_1176 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_522 (ec91734_3117_1_1038 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_522 ec91734_3117_1_73 (ec91734_3117_1_1038 P u) (ec91734_3117_1_1169 P u)

omit h in
theorem ec91734_3117_1_1177 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_3117_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_522) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_522 ec91734_3117_1_73 (ec91734_3117_1_1038 P u) (ec91734_3117_1_1169 P u)

omit h in
theorem ec91734_3117_1_1183 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_510 (ec91734_3117_1_1036 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_510 ec91734_3117_1_78 (ec91734_3117_1_1036 P u) (ec91734_3117_1_1176 P u)

omit h in
theorem ec91734_3117_1_1184 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) ec91734_3117_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_510) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_510 ec91734_3117_1_78 (ec91734_3117_1_1036 P u) (ec91734_3117_1_1176 P u)

omit h in
theorem ec91734_3117_1_1185 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_3117_1_78) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_510) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_510 ec91734_3117_1_78 (ec91734_3117_1_1036 P u) (ec91734_3117_1_1176 P u)

omit h in
theorem ec91734_3117_1_1190 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_136 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_504) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_504 (ec91734_3117_1_136 P) (ec91734_3117_1_1033 P u) (ec91734_3117_1_1183 P u)

omit h in
theorem ec91734_3117_1_1191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (ec91734_3117_1_136 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_504) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_504 (ec91734_3117_1_136 P) (ec91734_3117_1_1033 P u) (ec91734_3117_1_1183 P u)

omit h in
theorem ec91734_3117_1_1192 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_504 (ec91734_3117_1_1033 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_504 (ec91734_3117_1_136 P) (ec91734_3117_1_1033 P u) (ec91734_3117_1_1183 P u)

omit h in
theorem ec91734_3117_1_1196 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec91734_3117_1_943 P u) (ec91734_3117_1_940 P u)) ec91734_3117_1_315 → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec91734_3117_1_1024 P u) (ec91734_3117_1_891 P u)) ec91734_3117_1_315 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1174 P u (@ec91734_3117_1_35 (ec91734_3117_1_569 P u) (ec91734_3117_1_766 P u) (ec91734_3117_1_802 P) (ec91734_3117_1_864 P) (ec91734_3117_1_940 P u) (@ec91734_3117_1_678 (ec91734_3117_1_62 P u) (ec91734_3117_1_765 P u) (ec91734_3117_1_766 P u) ec91734_3117_1_726 (ec91734_3117_1_1030 P u) (@ec91734_3117_1_474 (ec91734_3117_1_765 P u) (ec91734_3117_1_766 P u) ec91734_3117_1_315 (ec91734_3117_1_766 P u) (@ec91734_3117_1_379 (ec91734_3117_1_630 P u) ec91734_3117_1_315 (ec91734_3117_1_632 P u) ec91734_3117_1_315 (ec91734_3117_1_766 P u) (ec91734_3117_1_541 (ec91734_3117_1_62 P u) ec91734_3117_1_318 ec91734_3117_1_861) ec91734_3117_1_374 (ec91734_3117_1_771 P u)) (ec91734_3117_1_772 P u) (ec91734_3117_1_771 P u))) (ec91734_3117_1_1080 P) (@ec91734_3117_1_53 (ec91734_3117_1_766 P u) (ec91734_3117_1_864 P) (ec91734_3117_1_856 P) (ec91734_3117_1_940 P u) (@ec91734_3117_1_56 (ec91734_3117_1_832 P) ec91734_3117_1_315 (ec91734_3117_1_829 P) ec91734_3117_1_315 (@ec91734_3117_1_33 (ec91734_3117_1_670 P) ec91734_3117_1_318 ec91734_3117_1_308 ec91734_3117_1_244 ec91734_3117_1_875) ec91734_3117_1_54) (@ec91734_3117_1_376 (ec91734_3117_1_856 P) (ec91734_3117_1_856 P) (ec91734_3117_1_632 P u) (ec91734_3117_1_43 (ec91734_3117_1_856 P)))))

omit h in
theorem ec91734_3117_1_1197 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_512 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_489) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_489 (ec91734_3117_1_512 P) (ec91734_3117_1_1029 P u) (ec91734_3117_1_1192 P u)

omit h in
theorem ec91734_3117_1_1198 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_489 (ec91734_3117_1_1029 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_489 (ec91734_3117_1_512 P) (ec91734_3117_1_1029 P u) (ec91734_3117_1_1192 P u)

omit h in
theorem ec91734_3117_1_1199 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (ec91734_3117_1_512 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_489) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_489 (ec91734_3117_1_512 P) (ec91734_3117_1_1029 P u) (ec91734_3117_1_1192 P u)

omit h in
theorem ec91734_3117_1_1200 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec91734_3117_1_1024 P u) (ec91734_3117_1_891 P u)) ec91734_3117_1_315 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1196 P u (@ec91734_3117_1_32 (ec91734_3117_1_619 P u) (ec91734_3117_1_864 P) (ec91734_3117_1_632 P u) (ec91734_3117_1_856 P) ec91734_3117_1_315 (@ec91734_3117_1_55 ec91734_3117_1_250 ec91734_3117_1_313 (ec91734_3117_1_62 P u) ec91734_3117_1_318 ec91734_3117_1_889) (@ec91734_3117_1_32 (ec91734_3117_1_832 P) ec91734_3117_1_315 (ec91734_3117_1_829 P) ec91734_3117_1_315 ec91734_3117_1_315 (@ec91734_3117_1_55 ec91734_3117_1_308 ec91734_3117_1_244 (ec91734_3117_1_670 P) ec91734_3117_1_318 (@ec91734_3117_1_170 (ec91734_3117_1_468 ec91734_3117_1_244) (nat_lit 0) (@ec91734_3117_1_427 ec91734_3117_1_308 ec91734_3117_1_244 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 0)) ec91734_3117_1_383 ec91734_3117_1_508 ec91734_3117_1_251 ec91734_3117_1_68))) (ec91734_3117_1_43 ec91734_3117_1_315)))

omit h in
theorem ec91734_3117_1_1202 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_3117_1_132 ec91734_3117_1_315 → @Eq.{1} Real (ec91734_3117_1_1031 P u) ec91734_3117_1_132 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ @Mathlib.Tactic.Ring.of_eq.{1} Real (ec91734_3117_1_1031 P u) ec91734_3117_1_132 ec91734_3117_1_315 (ec91734_3117_1_1200 P u)

omit h in
theorem ec91734_3117_1_1203 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_3117_1_1031 P u) ec91734_3117_1_132 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1202 P u (@Mathlib.Tactic.Ring.cast_zero.{0} Real Real.instCommSemiring ec91734_3117_1_132 ec91734_3117_1_428)

omit h in
theorem ec91734_3117_1_1206 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Prop (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec91734_3117_1_26) (ec91734_3117_1_1031 P u) ec91734_3117_1_316) (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec91734_3117_1_26) ec91734_3117_1_132 ec91734_3117_1_316) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ @ec91734_3117_1_10 (ec91734_3117_1_1031 P u) ec91734_3117_1_132 (fun (_a : Real) ↦ @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec91734_3117_1_26) _a ec91734_3117_1_316) (ec91734_3117_1_1203 P u)

omit h in
theorem ec91734_3117_1_1207 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_470 (ec91734_3117_1_1027 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_470 (ec91734_3117_1_527 P) (ec91734_3117_1_1027 P u) (ec91734_3117_1_1198 P u)

omit h in
theorem ec91734_3117_1_1208 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (ec91734_3117_1_527 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_470) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_470 (ec91734_3117_1_527 P) (ec91734_3117_1_1027 P u) (ec91734_3117_1_1198 P u)

omit h in
theorem ec91734_3117_1_1209 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_527 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_470) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_470 (ec91734_3117_1_527 P) (ec91734_3117_1_1027 P u) (ec91734_3117_1_1198 P u)

omit h in
theorem ec91734_3117_1_1210 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec91734_3117_1_26) (ec91734_3117_1_1031 P u) ec91734_3117_1_316 → @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec91734_3117_1_26) ec91734_3117_1_132 ec91734_3117_1_316 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ @Eq.mp.{0} (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec91734_3117_1_26) (ec91734_3117_1_1031 P u) ec91734_3117_1_316) (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec91734_3117_1_26) ec91734_3117_1_132 ec91734_3117_1_316) (ec91734_3117_1_1206 P u)

omit h in
theorem ec91734_3117_1_1216 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (ec91734_3117_1_434 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_464) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_464 (ec91734_3117_1_434 P) (ec91734_3117_1_1026 P u) (ec91734_3117_1_1207 P u)

omit h in
theorem ec91734_3117_1_1217 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_434 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_464) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_464 (ec91734_3117_1_434 P) (ec91734_3117_1_1026 P u) (ec91734_3117_1_1207 P u)

omit h in
theorem ec91734_3117_1_1218 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_464 (ec91734_3117_1_1026 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_464 (ec91734_3117_1_434 P) (ec91734_3117_1_1026 P u) (ec91734_3117_1_1207 P u)

omit h in
theorem ec91734_3117_1_1221 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (ec91734_3117_1_416 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_440) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_440 (ec91734_3117_1_416 P) (ec91734_3117_1_1023 P u) (ec91734_3117_1_1218 P u)

omit h in
theorem ec91734_3117_1_1222 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_416 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_440) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_440 (ec91734_3117_1_416 P) (ec91734_3117_1_1023 P u) (ec91734_3117_1_1218 P u)

omit h in
theorem ec91734_3117_1_1223 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_440 (ec91734_3117_1_1023 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_440 (ec91734_3117_1_416 P) (ec91734_3117_1_1023 P u) (ec91734_3117_1_1218 P u)

omit h in
theorem ec91734_3117_1_1227 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_431 (ec91734_3117_1_1017 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_431 (ec91734_3117_1_693 P) (ec91734_3117_1_1017 P u) (ec91734_3117_1_1223 P u)

omit h in
theorem ec91734_3117_1_1228 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_693 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_431) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_431 (ec91734_3117_1_693 P) (ec91734_3117_1_1017 P u) (ec91734_3117_1_1223 P u)

omit h in
theorem ec91734_3117_1_1229 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (ec91734_3117_1_693 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_431) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_431 (ec91734_3117_1_693 P) (ec91734_3117_1_1017 P u) (ec91734_3117_1_1223 P u)

omit h in
theorem ec91734_3117_1_1231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_605 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_410) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_410 (ec91734_3117_1_605 P) (ec91734_3117_1_1011 P u) (ec91734_3117_1_1227 P u)

omit h in
theorem ec91734_3117_1_1232 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_410 (ec91734_3117_1_1011 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_410 (ec91734_3117_1_605 P) (ec91734_3117_1_1011 P u) (ec91734_3117_1_1227 P u)

omit h in
theorem ec91734_3117_1_1233 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (ec91734_3117_1_605 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_410) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_410 (ec91734_3117_1_605 P) (ec91734_3117_1_1011 P u) (ec91734_3117_1_1227 P u)

omit h in
theorem ec91734_3117_1_1238 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_395 (ec91734_3117_1_995 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_395 (ec91734_3117_1_838 P) (ec91734_3117_1_995 P u) (ec91734_3117_1_1232 P u)

omit h in
theorem ec91734_3117_1_1239 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (ec91734_3117_1_838 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_395) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_395 (ec91734_3117_1_838 P) (ec91734_3117_1_995 P u) (ec91734_3117_1_1232 P u)

omit h in
theorem ec91734_3117_1_1240 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_838 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_395) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_395 (ec91734_3117_1_838 P) (ec91734_3117_1_995 P u) (ec91734_3117_1_1232 P u)

omit h in
theorem ec91734_3117_1_1242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_370 (ec91734_3117_1_978 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_370 (ec91734_3117_1_436 P) (ec91734_3117_1_978 P u) (ec91734_3117_1_1238 P u)

omit h in
theorem ec91734_3117_1_1243 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_436 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_370) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_370 (ec91734_3117_1_436 P) (ec91734_3117_1_978 P u) (ec91734_3117_1_1238 P u)

omit h in
theorem ec91734_3117_1_1244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (ec91734_3117_1_436 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_370) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_370 (ec91734_3117_1_436 P) (ec91734_3117_1_978 P u) (ec91734_3117_1_1238 P u)

omit h in
theorem ec91734_3117_1_1247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_331 (ec91734_3117_1_962 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_331 (ec91734_3117_1_469 P) (ec91734_3117_1_962 P u) (ec91734_3117_1_1242 P u)

omit h in
theorem ec91734_3117_1_1248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (ec91734_3117_1_469 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_331) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_331 (ec91734_3117_1_469 P) (ec91734_3117_1_962 P u) (ec91734_3117_1_1242 P u)

omit h in
theorem ec91734_3117_1_1249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_469 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_331) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_331 (ec91734_3117_1_469 P) (ec91734_3117_1_962 P u) (ec91734_3117_1_1242 P u)

omit h in
theorem ec91734_3117_1_1251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_107 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_284) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_284 (ec91734_3117_1_107 P) (ec91734_3117_1_950 P u) (ec91734_3117_1_1247 P u)

omit h in
theorem ec91734_3117_1_1252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_284 (ec91734_3117_1_950 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_284 (ec91734_3117_1_107 P) (ec91734_3117_1_950 P u) (ec91734_3117_1_1247 P u)

omit h in
theorem ec91734_3117_1_1253 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (ec91734_3117_1_107 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_284) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_284 (ec91734_3117_1_107 P) (ec91734_3117_1_950 P u) (ec91734_3117_1_1247 P u)

omit h in
theorem ec91734_3117_1_1257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_232 (ec91734_3117_1_839 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_232 (ec91734_3117_1_786 P) (ec91734_3117_1_839 P u) (ec91734_3117_1_1252 P u)

omit h in
theorem ec91734_3117_1_1258 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_786 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_232) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_232 (ec91734_3117_1_786 P) (ec91734_3117_1_839 P u) (ec91734_3117_1_1252 P u)

omit h in
theorem ec91734_3117_1_1259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (ec91734_3117_1_786 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_232) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_232 (ec91734_3117_1_786 P) (ec91734_3117_1_839 P u) (ec91734_3117_1_1252 P u)

omit h in
theorem ec91734_3117_1_1262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_675 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_160) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_160 (ec91734_3117_1_675 P) (ec91734_3117_1_595 P u) (ec91734_3117_1_1257 P u)

omit h in
theorem ec91734_3117_1_1263 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (ec91734_3117_1_675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_160) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_160 (ec91734_3117_1_675 P) (ec91734_3117_1_595 P u) (ec91734_3117_1_1257 P u)

omit h in
theorem ec91734_3117_1_1264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_160 (ec91734_3117_1_595 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_160 (ec91734_3117_1_675 P) (ec91734_3117_1_595 P u) (ec91734_3117_1_1257 P u)

omit h in
theorem ec91734_3117_1_1267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_112 ec91734_3117_1_540 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_112 (ec91734_3117_1_62 P u) ec91734_3117_1_540 (ec91734_3117_1_1264 P u)

omit h in
theorem ec91734_3117_1_1268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_3117_1_62 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_112 (ec91734_3117_1_62 P u) ec91734_3117_1_540 (ec91734_3117_1_1264 P u)

omit h in
theorem ec91734_3117_1_1269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (ec91734_3117_1_62 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_112 (ec91734_3117_1_62 P u) ec91734_3117_1_540 (ec91734_3117_1_1264 P u)

omit h in
theorem ec91734_3117_1_1272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_3117_1_430) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 ec91734_3117_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u ec91734_3117_1_7 ec91734_3117_1_430 ec91734_3117_1_255 (ec91734_3117_1_1267 P u)

omit h in
theorem ec91734_3117_1_1273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u) ec91734_3117_1_7 ec91734_3117_1_255 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1058 P u ec91734_3117_1_7 ec91734_3117_1_430 ec91734_3117_1_255 (ec91734_3117_1_1267 P u)

omit h in
theorem ec91734_3117_1_1274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) ec91734_3117_1_430 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 ec91734_3117_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u ec91734_3117_1_7 ec91734_3117_1_430 ec91734_3117_1_255 (ec91734_3117_1_1267 P u)

omit h in
theorem ec91734_3117_1_1277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) ec91734_3117_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_639 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1061 P u (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 88062214686593754629687738368)) (ec91734_3117_1_1273 P u)

omit h in
theorem ec91734_3117_1_1278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88062214686593754629687738368) ec91734_3117_1_639 (ec91734_3117_1_1056 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_3117_1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_639 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1062 P u (nat_lit 1) ec91734_3117_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 88062214686593754629687738368)) (ec91734_3117_1_1273 P u)

omit h in
theorem ec91734_3117_1_1391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u) ec91734_3117_1_234 (ec91734_3117_1_703 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_750 P u

omit h in
theorem ec91734_3117_1_1392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1063 P u

omit h in
theorem ec91734_3117_1_1393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_749 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_749 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_749 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_756 P u

omit h in
theorem ec91734_3117_1_1394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_749 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_749 P u) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_749 P u) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_757 P u

omit h in
theorem ec91734_3117_1_1395 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_749 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_749 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_758 P u

omit h in
theorem ec91734_3117_1_1396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u)) ec91734_3117_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_234 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1019 P u

omit h in
theorem ec91734_3117_1_1398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_749 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_749 P u) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_759 P u

omit h in
theorem ec91734_3117_1_1399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u) ec91734_3117_1_152 ec91734_3117_1_610 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_951 P u

omit h in
theorem ec91734_3117_1_1400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8246008400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8246008400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8246008400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_3117_1_234 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_751 P u

omit h in
theorem ec91734_3117_1_1401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_3117_1_1059 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1064 P u

omit h in
theorem ec91734_3117_1_1402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u) ec91734_3117_1_90 ec91734_3117_1_451 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_1000 P u

omit h in
theorem ec91734_3117_1_1403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_749 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_755 P u

omit h in
theorem ec91734_3117_1_1405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8246008400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8246008400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8246008400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8246008400) ec91734_3117_1_234 (ec91734_3117_1_703 P u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_3117_1_234 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_752 P u

omit h in
theorem ec91734_3117_1_1408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_749 P u) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_3117_1_749 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_3117_1_760 P u

omit h in
theorem ec91734_3117_1_1409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), Not (@LE.le.{0} Real Real.instLE (ec91734_3117_1_62 P u) (ec91734_3117_1_782 P)) → @LT.lt.{0} Real Real.instLT (ec91734_3117_1_782 P) (ec91734_3117_1_1397 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec91734_3117_1_62 P u) (ec91734_3117_1_782 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec91734_3117_1_1397 P u) (ec91734_3117_1_782 P) h

omit h in
theorem ec91734_3117_1_1410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → Not (@LE.le.{0} Real Real.instLE (ec91734_3117_1_62 P u) (ec91734_3117_1_782 P)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_3117_1_1397 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_3117_1_448 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec91734_3117_1_62 P u) (ec91734_3117_1_782 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91734_3117_1_1397 P u) (ec91734_3117_1_448 P) (@And.right (@LE.le.{0} Real Real.instLE (Real.exp (ec91734_3117_1_229 (ec91734_3117_1_17 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast ((by have ec_h := (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance); (try unfold HAdd.hAdd instHAdd instAddNat OfNat.ofNat instOfNatNat at ec_h); exact ec_h)))))) (ec91734_3117_1_1397 P u)) (@LE.le.{0} Real Real.instLE (ec91734_3117_1_1397 P u) (ec91734_3117_1_448 P)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.admissible P u h)) (ec91734_3117_1_1137 P u (ec91734_3117_1_1409 P u h_1))

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Expansion by elementary transports

Write each mask of the larger box as a word of elementary shifts and
apply them to the smaller box. The encoded lists admit simultaneous
transport in both directions with the required congruences.

Each step has its own index set representing the two box distributions.
We compose steps on the product of the index sets, matching the neighboring
lists exactly. The size remains polynomial in `q`.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion OAI.NumberTheory.ABC.Decoder Real

variable {P : ProbeParameters} {C : Setup P} {L u v : ℝ}

variable (b : Pad C L)

lemma refl (hu : Range P u) : Nonempty (Arc b u u (costBound P u) 1) :=
  ⟨{ I := Box P.s u
     card := by rw [pow_one]; exact card_box C hu.large hu.upper
     left := id
     right := id
     even_left := EvenFibers.id
     even_right := EvenFibers.id
     ride := FoldableTransport.refl.mono (costBound_pos P u).le }⟩

lemma compose {w d₁ d₂ d : ℝ} {e₁ e₂ : ℕ}
    (A : Arc b u v d₁ e₁) (B : Arc b v w d₂ e₂) (hd : d₁ + d₂ ≤ d) :
    Nonempty (Arc b u w d (e₁ + e₂)) := by
  refine ⟨{
    I := A.I × B.I
    card := by
      rw [Fintype.card_prod, pow_add]
      exact Nat.mul_le_mul A.card B.card
    left := A.left ∘ Prod.fst
    right := B.right ∘ Prod.snd
    even_left := A.even_left.comp EvenFibers.fst
    even_right := B.even_right.comp EvenFibers.snd
    ride := ?_ }⟩
  have mid : FoldableTransport C b.enc (Box.val ∘ A.right ∘ Prod.fst) (Box.val ∘ B.left ∘ Prod.snd) 0 :=
    .align (A.even_right.comp EvenFibers.fst) (B.even_left.comp EvenFibers.snd)
  exact (((A.ride.replicate EvenFibers.fst).trans mid).trans
    (B.ride.replicate EvenFibers.snd)).mono (by rwa [add_zero])

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


