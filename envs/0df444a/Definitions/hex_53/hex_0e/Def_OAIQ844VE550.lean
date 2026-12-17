-- Prove2me | Definitions.hex_53.hex_0e.Def_OAIQ844VE550
-- name    : OAIQ844VE550
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T05:38:23.132257+00:00
-- url     : https://prove2.me/theorems/530ea318-0193-5c50-b4d9-08e1cdb1f4e6
-- title:
--   Definitions bundle OAIQ844VE550 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 580 declarations of OpenAI's Lean: 200 definitions and 380 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_161`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_162`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_163`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_164`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_165`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_166`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_167`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_168`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_169`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_170`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_171`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_172`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_175`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_176`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_177`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_178`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_179`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_181`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_182`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_183`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_184`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_185`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_187`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_188`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_189`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_190`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_191`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_192`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_194`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_195`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_196`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_197`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_198`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_199`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_200`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_201`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_202`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_203`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2190_1_204` and 160 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_TransportSchedule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportSchedule.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE528`, `OAIQ844VE536` and `OAIQ844VE537` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE558`.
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
import Definitions.hex_e7.hex_9a.Def_OAIQ844VE528
import Definitions.hex_0b.hex_07.Def_OAIQ844VE536
import Definitions.hex_f8.hex_8f.Def_OAIQ844VE537

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
theorem ec85815_5526_1_2517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec85815_5526_1_66) ec85815_5526_1_1490 → @Eq.{1} Real ec85815_5526_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec85815_5526_1_66) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1461 ec85815_5526_1_1490) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2092 P C f ec85815_5526_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec85815_5526_1_66) ec85815_5526_1_1461 ec85815_5526_1_1490 (ec85815_5526_1_2467 P C f)

omit hf hc in
theorem ec85815_5526_1_2865 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_167 P) ec85815_5526_1_1403 → @Eq.{1} Real (ec85815_5526_1_167 P) (ec85815_5526_1_72 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1409 ec85815_5526_1_1403) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2093 P C f (ec85815_5526_1_72 P) (ec85815_5526_1_167 P) ec85815_5526_1_1409 ec85815_5526_1_1403 (ec85815_5526_1_2829 P C f)

omit hf hc in
theorem ec85815_5526_1_3019 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_707 P) ec85815_5526_1_1273 → @Eq.{1} Real (ec85815_5526_1_707 P) (ec85815_5526_1_108 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1334 ec85815_5526_1_1273) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2093 P C f (ec85815_5526_1_108 P) (ec85815_5526_1_707 P) ec85815_5526_1_1334 ec85815_5526_1_1273 (ec85815_5526_1_3013 P C f)

omit hf hc in
theorem ec85815_5526_1_3107 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_705 P) ec85815_5526_1_1240 → @Eq.{1} Real (ec85815_5526_1_705 P) (ec85815_5526_1_684 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1262 ec85815_5526_1_1240) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2093 P C f (ec85815_5526_1_684 P) (ec85815_5526_1_705 P) ec85815_5526_1_1262 ec85815_5526_1_1240 (ec85815_5526_1_3094 P C f)

omit hf hc in
theorem ec85815_5526_1_3117 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_50 f) ec85815_5526_1_1471 → @LE.le.{0} Real Real.instLE (ec85815_5526_1_705 P) (ec85815_5526_1_50 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1242 ec85815_5526_1_1471) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2088 P C f (ec85815_5526_1_705 P) (ec85815_5526_1_50 f) ec85815_5526_1_1242 ec85815_5526_1_1471 (ec85815_5526_1_3102 P C f)

omit hf hc in
theorem ec85815_5526_1_3122 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_5526_1_103 P))) (Nat.mul (nat_lit 300) ec85815_5526_1_1237) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2095 P C f (ec85815_5526_1_103 P) ec85815_5526_1_1237 (nat_lit 300) (ec85815_5526_1_3114 P C f)

omit hf hc in
theorem ec85815_5526_1_3132 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_529 P) ec85815_5526_1_1231 → @Eq.{1} Real (ec85815_5526_1_529 P) (ec85815_5526_1_166 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1244 ec85815_5526_1_1231) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2093 P C f (ec85815_5526_1_166 P) (ec85815_5526_1_529 P) ec85815_5526_1_1244 ec85815_5526_1_1231 (ec85815_5526_1_3122 P C f)

omit hf hc in
theorem ec85815_5526_1_3141 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec85815_5526_1_1217 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2094 P C f (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5526_1_1217 (ec85815_5526_1_3130 P C f)

omit hf hc in
theorem ec85815_5526_1_3158 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_108 P) ec85815_5526_1_1333 → @Eq.{1} Real (ec85815_5526_1_108 P) (ec85815_5526_1_9 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1217 ec85815_5526_1_1333) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2093 P C f (ec85815_5526_1_9 P) (ec85815_5526_1_108 P) ec85815_5526_1_1217 ec85815_5526_1_1333 (ec85815_5526_1_3141 P C f)

omit hf hc in
theorem ec85815_5526_1_3180 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_5526_1_519) (Nat.mul (nat_lit 100) ec85815_5526_1_1179) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2086 P C f ec85815_5526_1_519 ec85815_5526_1_1179 (nat_lit 100) (ec85815_5526_1_3165 P C f)

omit hf hc in
theorem ec85815_5526_1_3181 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) ec85815_5526_1_71 ec85815_5526_1_1454 → @Eq.{1} Real ec85815_5526_1_71 ec85815_5526_1_519 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1177 ec85815_5526_1_1454) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2093 P C f ec85815_5526_1_519 ec85815_5526_1_71 ec85815_5526_1_1177 ec85815_5526_1_1454 (ec85815_5526_1_3163 P C f)

omit hf hc in
theorem ec85815_5526_1_3186 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_5526_1_167 P) (ec85815_5526_1_72 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1409 ec85815_5526_1_1403) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2865 P C f (ec85815_5526_1_2879 P C f)

omit hf hc in
theorem ec85815_5526_1_3187 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1409 ec85815_5526_1_1403) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3186 P C f (ec85815_5526_1_73 P)

omit hf hc in
theorem ec85815_5526_1_3199 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 7549747199)) ec85815_5526_1_1697) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1697 Bool.false (nat_lit 7549747199) (ec85815_5526_1_3187 P C f)

omit hf hc in
theorem ec85815_5526_1_3200 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_5526_1_134)) (Nat.mul (nat_lit 69) ec85815_5526_1_1153) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2095 P C f ec85815_5526_1_134 ec85815_5526_1_1153 (nat_lit 69) (ec85815_5526_1_3191 P C f)

omit hf hc in
theorem ec85815_5526_1_3208 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5526_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add (nat_lit 0) ec85815_5526_1_1146) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2090 P C f OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5526_1_134 (nat_lit 0) ec85815_5526_1_1146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_5526_1_2082 P C f)) (ec85815_5526_1_3192 P C f)

omit hf hc in
theorem ec85815_5526_1_3209 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add (nat_lit 0) ec85815_5526_1_1146) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3208 P C f OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hf hc in
theorem ec85815_5526_1_3210 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) ec85815_5526_1_544 ec85815_5526_1_1200 → @LT.lt.{0} Real Real.instLT ec85815_5526_1_197 ec85815_5526_1_544 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1162 ec85815_5526_1_1200) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2090 P C f ec85815_5526_1_197 ec85815_5526_1_544 ec85815_5526_1_1162 ec85815_5526_1_1200 (ec85815_5526_1_3200 P C f)

omit hf hc in
theorem ec85815_5526_1_3215 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 31000976603972)) ec85815_5526_1_1160) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1160 Bool.true (nat_lit 31000976603972) (ec85815_5526_1_3209 P C f)

omit hf hc in
theorem ec85815_5526_1_3216 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LE.le.{0} Real Real.instLE (ec85815_5526_1_705 P) (ec85815_5526_1_50 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1242 ec85815_5526_1_1471) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3117 P C f (ec85815_5526_1_2380 P C f)

omit hf hc in
theorem ec85815_5526_1_3218 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1242 ec85815_5526_1_1471) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5526_1_3216 P C f (ec85815_5526_1_1501 P f hf)

omit hf hc in
theorem ec85815_5526_1_3224 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_5526_1_1683) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1683 Bool.false (nat_lit 12799) (ec85815_5526_1_3218 P C f hf)

omit hf hc in
theorem ec85815_5526_1_3229 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1186 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1686 ec85815_5526_1_1186) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1686 ec85815_5526_1_1186 Bool.false Bool.true (ec85815_5526_1_3224 P C f hf)

omit hf hc in
theorem ec85815_5526_1_3265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real ec85815_5526_1_71 ec85815_5526_1_519 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1177 ec85815_5526_1_1454) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3181 P C f (ec85815_5526_1_2537 P C f)

omit hf hc in
theorem ec85815_5526_1_3266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1177 ec85815_5526_1_1454) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3265 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit hf hc in
theorem ec85815_5526_1_3271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 13589544952319)) ec85815_5526_1_1649) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1649 Bool.false (nat_lit 13589544952319) (ec85815_5526_1_3266 P C f)

omit hf hc in
theorem ec85815_5526_1_3276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1744 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1656 ec85815_5526_1_1744) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1656 ec85815_5526_1_1744 Bool.false Bool.false (ec85815_5526_1_3271 P C f)

omit hf hc in
theorem ec85815_5526_1_3328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_5526_1_108 P) (ec85815_5526_1_9 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1217 ec85815_5526_1_1333) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3158 P C f (ec85815_5526_1_3011 P C f)

omit hf hc in
theorem ec85815_5526_1_3329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1217 ec85815_5526_1_1333) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3328 P C f (ec85815_5526_1_40 P)

omit hf hc in
theorem ec85815_5526_1_3332 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 25599)) ec85815_5526_1_1610) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1610 Bool.false (nat_lit 25599) (ec85815_5526_1_3329 P C f)

omit hf hc in
theorem ec85815_5526_1_3334 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1701 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1616 ec85815_5526_1_1701) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1616 ec85815_5526_1_1701 Bool.false Bool.false (ec85815_5526_1_3332 P C f)

omit hf hc in
theorem ec85815_5526_1_3339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_5526_1_705 P) (ec85815_5526_1_684 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1262 ec85815_5526_1_1240) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3107 P C f (ec85815_5526_1_3103 P C f)

omit hf hc in
theorem ec85815_5526_1_3341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1262 ec85815_5526_1_1240) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3339 P C f (ec85815_5526_1_694 P)

omit hf hc in
theorem ec85815_5526_1_3342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_5526_1_1599) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1599 Bool.false (nat_lit 12799) (ec85815_5526_1_3341 P C f)

omit hf hc in
theorem ec85815_5526_1_3344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1636 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1604 ec85815_5526_1_1636) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1604 ec85815_5526_1_1636 Bool.false Bool.false (ec85815_5526_1_3342 P C f)

omit hf hc in
theorem ec85815_5526_1_3346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_5526_1_529 P) (ec85815_5526_1_166 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1244 ec85815_5526_1_1231) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3132 P C f (ec85815_5526_1_3124 P C f)

omit hf hc in
theorem ec85815_5526_1_3347 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1244 ec85815_5526_1_1231) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3346 P C f (ec85815_5526_1_431 P)

omit hf hc in
theorem ec85815_5526_1_3351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 7549747199)) ec85815_5526_1_1578) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1578 Bool.false (nat_lit 7549747199) (ec85815_5526_1_3347 P C f)

omit hf hc in
theorem ec85815_5526_1_3369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LT.lt.{0} Real Real.instLT ec85815_5526_1_197 ec85815_5526_1_544 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1162 ec85815_5526_1_1200) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3210 P C f (ec85815_5526_1_3180 P C f)

omit hf hc in
theorem ec85815_5526_1_3370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1162 ec85815_5526_1_1200) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3369 P C f OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit hf hc in
theorem ec85815_5526_1_3373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 451040182016)) ec85815_5526_1_1528) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1528 Bool.true (nat_lit 451040182016) (ec85815_5526_1_3370 P C f)

omit hf hc in
theorem ec85815_5526_1_3377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1593 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1537 ec85815_5526_1_1593) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1537 ec85815_5526_1_1593 Bool.true Bool.false (ec85815_5526_1_3373 P C f)

omit hf hc in
theorem ec85815_5526_1_3385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1686 ec85815_5526_1_1186) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5526_1_3229 P C f hf (ec85815_5526_1_3215 P C f)

omit hf hc in
theorem ec85815_5526_1_3387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1795 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1769 ec85815_5526_1_1795) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1769 ec85815_5526_1_1795 Bool.true Bool.true (ec85815_5526_1_3385 P C f hf)

omit hf hc in
theorem ec85815_5526_1_3407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1616 ec85815_5526_1_1701) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3334 P C f (ec85815_5526_1_3199 P C f)

omit hf hc in
theorem ec85815_5526_1_3427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1537 ec85815_5526_1_1593) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3377 P C f (ec85815_5526_1_3351 P C f)

omit hf hc in
theorem ec85815_5526_1_3442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1769 ec85815_5526_1_1795) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5526_1_3387 P C f hf (ec85815_5526_1_3427 P C f)

omit hf hc in
theorem ec85815_5526_1_3443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1921 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1888 ec85815_5526_1_1921) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1888 ec85815_5526_1_1921 Bool.true Bool.false (ec85815_5526_1_3442 P C f hf)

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

variable {P}
  {u : ℝ}

theorem ec91734_2190_1_4 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

theorem ec91734_2190_1_6 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

theorem ec91734_2190_1_10 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1

theorem ec91734_2190_1_18 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91734_2190_1_6 P).1

theorem ec91734_2190_1_27 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec91734_2190_1_39 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_37

@[reducible] noncomputable def ec91734_2190_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_30

@[reducible] noncomputable def ec91734_2190_1_41 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_34

@[reducible] noncomputable def ec91734_2190_1_42 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_30

@[reducible] noncomputable def ec91734_2190_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_34

@[reducible] noncomputable def ec91734_2190_1_46 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_37

@[reducible] noncomputable def ec91734_2190_1_47 :
    Nat :=
  ec91734_2190_1_42 (nat_lit 1)

@[reducible] noncomputable def ec91734_2190_1_49 :
    Nat :=
  ec91734_2190_1_39 (nat_lit 1)

@[reducible] noncomputable def ec91734_2190_1_51 :
    Nat :=
  ec91734_2190_1_40 (nat_lit 1)

@[reducible] noncomputable def ec91734_2190_1_52 :
    Nat :=
  ec91734_2190_1_46 (nat_lit 1)

@[reducible] noncomputable def ec91734_2190_1_53 :
    Nat :=
  ec91734_2190_1_43 (nat_lit 1)

theorem ec91734_2190_1_59 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) u → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2190_1_32 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2190_1_32 P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) u → @LT.lt.{0} Real Real.instLT (ec91734_2190_1_32 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2190_1_32 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT u (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2190_1_32 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2190_1_32 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT u (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec91734_2190_1_32 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2190_1_32 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) u → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2190_1_32 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2190_1_32 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) u → @LE.le.{0} Real Real.instLE (ec91734_2190_1_32 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2190_1_32 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE u (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2190_1_32 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2190_1_32 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE u (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec91734_2190_1_32 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2190_1_32 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) u → @LE.le.{0} Real Real.instLE u (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2190_1_32 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2190_1_32 P) → @LE.le.{0} Real Real.instLE (ec91734_2190_1_32 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2190_1_32 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2190_1_32 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2190_1_32 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false u) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2190_1_32 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2190_1_32 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u (ec91734_2190_1_32 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false u) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2190_1_32 P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false u (ec91734_2190_1_32 P)

@[reducible] noncomputable def ec91734_2190_1_60 :
    Nat :=
  ec91734_2190_1_40 ec91734_2190_1_13

@[reducible] noncomputable def ec91734_2190_1_61 :
    Nat :=
  Nat.mul (nat_lit 20) ec91734_2190_1_53

@[reducible] noncomputable def ec91734_2190_1_62 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec91734_2190_1_52

@[reducible] noncomputable def ec91734_2190_1_63 :
    Nat :=
  ec91734_2190_1_41 ec91734_2190_1_16

@[reducible] noncomputable def ec91734_2190_1_64 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_2190_1_51

@[reducible] noncomputable def ec91734_2190_1_65 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_2190_1_49

@[reducible] noncomputable def ec91734_2190_1_67 :
    Nat :=
  ec91734_2190_1_42 ec91734_2190_1_13

@[reducible] noncomputable def ec91734_2190_1_68 :
    Nat :=
  ec91734_2190_1_43 ec91734_2190_1_16

@[reducible] noncomputable def ec91734_2190_1_69 :
    Nat :=
  ec91734_2190_1_39 ec91734_2190_1_5

@[reducible] noncomputable def ec91734_2190_1_74 :
    Nat :=
  Nat.add ec91734_2190_1_68 (nat_lit 0)

@[reducible] noncomputable def ec91734_2190_1_75 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec91734_2190_1_65

theorem ec91734_2190_1_78 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2190_1_1 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2190_1_1 P) ec91734_2190_1_36)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2190_1_1 P) ec91734_2190_1_36)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec91734_2190_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2190_1_1 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2190_1_1 P) → @LE.le.{0} Real Real.instLE (ec91734_2190_1_1 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2190_1_1 P) ec91734_2190_1_36) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec91734_2190_1_1 P) ec91734_2190_1_36 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec91734_2190_1_81 :
    Nat :=
  Nat.add ec91734_2190_1_67 ec91734_2190_1_47

@[reducible] noncomputable def ec91734_2190_1_86 :
    Nat :=
  Nat.add ec91734_2190_1_61 ec91734_2190_1_63

@[reducible] noncomputable def ec91734_2190_1_87 :
    Nat :=
  Nat.add ec91734_2190_1_62 ec91734_2190_1_69

theorem ec91734_2190_1_100 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec91734_2190_1_30 (ec91734_2190_1_83 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec91734_2190_1_30 (ec91734_2190_1_83 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_30 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec91734_2190_1_30 (ec91734_2190_1_83 P)

theorem ec91734_2190_1_102 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec91734_2190_1_30 (ec91734_2190_1_83 P) ec91734_2190_1_30 (ec91734_2190_1_83 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec91734_2190_1_30 (ec91734_2190_1_83 P)

theorem ec91734_2190_1_103 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec91734_2190_1_30 (ec91734_2190_1_83 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec91734_2190_1_30 (ec91734_2190_1_83 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_30 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec91734_2190_1_30 (ec91734_2190_1_83 P)

theorem ec91734_2190_1_106 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_101 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2190_1_101 P)

@[reducible] noncomputable def ec91734_2190_1_109 :
    Nat :=
  Nat.add ec91734_2190_1_64 ec91734_2190_1_81

theorem ec91734_2190_1_110 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec91734_2190_1_93) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec91734_2190_1_93 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

theorem ec91734_2190_1_116 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91734_2190_1_113 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91734_2190_1_113 P))) (ec91734_2190_1_113 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91734_2190_1_113 P)

theorem ec91734_2190_1_126 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2190_1_115 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2190_1_115 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2190_1_115 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2190_1_115 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec91734_2190_1_115 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2190_1_115 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec91734_2190_1_115 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2190_1_115 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2190_1_115 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2190_1_115 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2190_1_115 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2190_1_115 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91734_2190_1_115 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2190_1_115 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91734_2190_1_115 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2190_1_115 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2190_1_115 P) → @LE.le.{0} Real Real.instLE (ec91734_2190_1_115 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2190_1_115 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2190_1_115 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2190_1_115 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2190_1_115 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2190_1_115 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2190_1_115 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2190_1_115 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2190_1_115 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec91734_2190_1_115 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

theorem ec91734_2190_1_138 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91734_2190_1_135 P u))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91734_2190_1_135 P u))) (ec91734_2190_1_135 P u)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91734_2190_1_135 P u)

theorem ec91734_2190_1_145 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_2190_1_37 ec91734_2190_1_134 ec91734_2190_1_37 ec91734_2190_1_134 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec91734_2190_1_37 ec91734_2190_1_134

theorem ec91734_2190_1_146 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_2190_1_37 ec91734_2190_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec91734_2190_1_37 ec91734_2190_1_134) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_37 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec91734_2190_1_37 ec91734_2190_1_134

theorem ec91734_2190_1_148 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_2190_1_37 ec91734_2190_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec91734_2190_1_37 ec91734_2190_1_134) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_37 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec91734_2190_1_37 ec91734_2190_1_134

theorem ec91734_2190_1_152 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_101 P) ec91734_2190_1_64 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_101 P) ec91734_2190_1_81 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_101 P) (Nat.add ec91734_2190_1_64 ec91734_2190_1_81) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2190_1_101 P) ec91734_2190_1_64 ec91734_2190_1_81

theorem ec91734_2190_1_156 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec91734_2190_1_34 (ec91734_2190_1_150 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec91734_2190_1_34 (ec91734_2190_1_150 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_34 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 84) ec91734_2190_1_34 (ec91734_2190_1_150 P)

theorem ec91734_2190_1_157 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec91734_2190_1_34 (ec91734_2190_1_150 P) ec91734_2190_1_34 (ec91734_2190_1_150 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 84) ec91734_2190_1_34 (ec91734_2190_1_150 P)

theorem ec91734_2190_1_158 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec91734_2190_1_34 (ec91734_2190_1_150 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec91734_2190_1_34 (ec91734_2190_1_150 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_34 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 84) ec91734_2190_1_34 (ec91734_2190_1_150 P)

theorem ec91734_2190_1_159 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2190_1_35 P) ec91734_2190_1_96) (ec91734_2190_1_35 P) Bool.false (nat_lit 1) (nat_lit 20) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec91734_2190_1_35 P) ec91734_2190_1_96 Bool.false (nat_lit 1) (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec91734_2190_1_85 Bool.false (nat_lit 20) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 20)))

@[reducible] noncomputable def ec91734_2190_1_161 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160

@[reducible] noncomputable def ec91734_2190_1_162 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160

@[reducible] noncomputable def ec91734_2190_1_163 :
    Nat :=
  ec91734_2190_1_162 (nat_lit 1)

@[reducible] noncomputable def ec91734_2190_1_164 :
    Nat :=
  ec91734_2190_1_161 (nat_lit 1)

@[reducible] noncomputable def ec91734_2190_1_165 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_11

@[reducible] noncomputable def ec91734_2190_1_166 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec91734_2190_1_163

@[reducible] noncomputable def ec91734_2190_1_167 :
    Nat :=
  Nat.mul (nat_lit 69) ec91734_2190_1_164

@[reducible] noncomputable def ec91734_2190_1_168 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_11

@[reducible] noncomputable def ec91734_2190_1_169 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_2190_1_163

@[reducible] noncomputable def ec91734_2190_1_170 :
    Nat :=
  Nat.mul (nat_lit 100) ec91734_2190_1_168

@[reducible] noncomputable def ec91734_2190_1_171 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_31

@[reducible] noncomputable def ec91734_2190_1_172 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_31

theorem ec91734_2190_1_173 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec91734_2190_1_30 (ec91734_2190_1_83 P) ec91734_2190_1_13 (ec91734_2190_1_50 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec91734_2190_1_30 (ec91734_2190_1_83 P) ec91734_2190_1_13 (ec91734_2190_1_35 P) (ec91734_2190_1_50 P) (ec91734_2190_1_102 P)

theorem ec91734_2190_1_174 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec91734_2190_1_30 (ec91734_2190_1_83 P)) (ec91734_2190_1_35 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_30 ec91734_2190_1_13) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2190_1_103 P ec91734_2190_1_13 (ec91734_2190_1_35 P) (ec91734_2190_1_50 P) (ec91734_2190_1_102 P)

@[reducible] noncomputable def ec91734_2190_1_175 :
    Nat :=
  Nat.mul (nat_lit 594) ec91734_2190_1_165

@[reducible] noncomputable def ec91734_2190_1_176 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3039872439807)) ec91734_2190_1_169

@[reducible] noncomputable def ec91734_2190_1_177 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_56

@[reducible] noncomputable def ec91734_2190_1_178 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_56

@[reducible] noncomputable def ec91734_2190_1_179 :
    Nat :=
  Nat.mul (nat_lit 387) ec91734_2190_1_172

theorem ec91734_2190_1_180 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (ec91734_2190_1_111 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91734_2190_1_111 P)).1 (ec91734_2190_1_6 P).2

@[reducible] noncomputable def ec91734_2190_1_181 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_66

@[reducible] noncomputable def ec91734_2190_1_182 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_66

@[reducible] noncomputable def ec91734_2190_1_183 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_73

@[reducible] noncomputable def ec91734_2190_1_184 :
    Nat :=
  Nat.mul (nat_lit 300) ec91734_2190_1_182

@[reducible] noncomputable def ec91734_2190_1_185 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_73

@[reducible] noncomputable def ec91734_2190_1_187 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_77

@[reducible] noncomputable def ec91734_2190_1_188 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_77

@[reducible] noncomputable def ec91734_2190_1_189 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_79

@[reducible] noncomputable def ec91734_2190_1_190 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_79

@[reducible] noncomputable def ec91734_2190_1_191 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_82

@[reducible] noncomputable def ec91734_2190_1_192 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_82

@[reducible] noncomputable def ec91734_2190_1_194 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_88

@[reducible] noncomputable def ec91734_2190_1_195 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_88

@[reducible] noncomputable def ec91734_2190_1_196 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_92

@[reducible] noncomputable def ec91734_2190_1_197 :
    Nat :=
  Nat.mul (nat_lit 10000) ec91734_2190_1_194

@[reducible] noncomputable def ec91734_2190_1_198 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_92

@[reducible] noncomputable def ec91734_2190_1_199 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_99

@[reducible] noncomputable def ec91734_2190_1_200 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_99

@[reducible] noncomputable def ec91734_2190_1_201 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_104

@[reducible] noncomputable def ec91734_2190_1_202 :
    Nat :=
  Nat.mul (nat_lit 20) ec91734_2190_1_200

@[reducible] noncomputable def ec91734_2190_1_203 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_104

@[reducible] noncomputable def ec91734_2190_1_204 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_108

@[reducible] noncomputable def ec91734_2190_1_205 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_108

@[reducible] noncomputable def ec91734_2190_1_206 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_112

@[reducible] noncomputable def ec91734_2190_1_207 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_112

@[reducible] noncomputable def ec91734_2190_1_208 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_114

@[reducible] noncomputable def ec91734_2190_1_209 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_114

@[reducible] noncomputable def ec91734_2190_1_210 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_118

@[reducible] noncomputable def ec91734_2190_1_211 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_118

theorem ec91734_2190_1_212 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec91734_2190_1_30 (ec91734_2190_1_83 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_30 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2190_1_103 P (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec91734_2190_1_173 P)

@[reducible] noncomputable def ec91734_2190_1_213 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_123

@[reducible] noncomputable def ec91734_2190_1_215 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_123

@[reducible] noncomputable def ec91734_2190_1_216 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_129

@[reducible] noncomputable def ec91734_2190_1_217 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_129

@[reducible] noncomputable def ec91734_2190_1_218 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_131

@[reducible] noncomputable def ec91734_2190_1_219 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_131

theorem ec91734_2190_1_220 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 19) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec91734_2190_1_121 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec91734_2190_1_35 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91734_2190_1_121 P) (ec91734_2190_1_35 P) Bool.false (nat_lit 1) (nat_lit 19) (ec91734_2190_1_159 P)

@[reducible] noncomputable def ec91734_2190_1_221 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_132

@[reducible] noncomputable def ec91734_2190_1_222 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_132

@[reducible] noncomputable def ec91734_2190_1_223 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_140

@[reducible] noncomputable def ec91734_2190_1_224 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_140

@[reducible] noncomputable def ec91734_2190_1_225 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_142

@[reducible] noncomputable def ec91734_2190_1_226 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_142

@[reducible] noncomputable def ec91734_2190_1_227 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91734_2190_1_224

@[reducible] noncomputable def ec91734_2190_1_228 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_144

@[reducible] noncomputable def ec91734_2190_1_229 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_144

@[reducible] noncomputable def ec91734_2190_1_230 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_149

@[reducible] noncomputable def ec91734_2190_1_231 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_149

@[reducible] noncomputable def ec91734_2190_1_232 :
    Nat :=
  Nat.mul (nat_lit 6) ec91734_2190_1_231

@[reducible] noncomputable def ec91734_2190_1_233 :
    Nat :=
  Nat.mul (nat_lit 2) ec91734_2190_1_230

@[reducible] noncomputable def ec91734_2190_1_234 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_151

@[reducible] noncomputable def ec91734_2190_1_235 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_151

@[reducible] noncomputable def ec91734_2190_1_236 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_153

@[reducible] noncomputable def ec91734_2190_1_237 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_153

@[reducible] noncomputable def ec91734_2190_1_238 :
    Nat :=
  ec91734_2190_1_162 ec91734_2190_1_154

@[reducible] noncomputable def ec91734_2190_1_239 :
    Nat :=
  ec91734_2190_1_161 ec91734_2190_1_154

@[reducible] noncomputable def ec91734_2190_1_240 :
    Nat :=
  Nat.mul (nat_lit 6) ec91734_2190_1_239

@[reducible] noncomputable def ec91734_2190_1_241 :
    Nat :=
  Nat.mul (nat_lit 256) ec91734_2190_1_238

@[reducible] noncomputable def ec91734_2190_1_242 :
    Nat :=
  Nat.add ec91734_2190_1_167 ec91734_2190_1_170

@[reducible] noncomputable def ec91734_2190_1_243 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 44227845631)) ec91734_2190_1_242

theorem ec91734_2190_1_244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2190_1_115 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91734_2190_1_126 P).1 (ec91734_2190_1_116 P).1 (ec91734_2190_1_180 P)

@[reducible] noncomputable def ec91734_2190_1_245 :
    Nat :=
  Nat.add ec91734_2190_1_184 ec91734_2190_1_178

theorem ec91734_2190_1_246 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_2190_1_37 ec91734_2190_1_134 ec91734_2190_1_5 ec91734_2190_1_71 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec91734_2190_1_37 ec91734_2190_1_134 ec91734_2190_1_5 ec91734_2190_1_105 ec91734_2190_1_71 ec91734_2190_1_145

@[reducible] noncomputable def ec91734_2190_1_247 :
    Nat :=
  ec91734_2190_1_7 ec91734_2190_1_245

@[reducible] noncomputable def ec91734_2190_1_248 :
    Nat :=
  Nat.add ec91734_2190_1_200 ec91734_2190_1_166

@[reducible] noncomputable def ec91734_2190_1_249 :
    Nat :=
  Nat.add ec91734_2190_1_188 ec91734_2190_1_190

@[reducible] noncomputable def ec91734_2190_1_251 :
    Nat :=
  Nat.add ec91734_2190_1_179 ec91734_2190_1_203

@[reducible] noncomputable def ec91734_2190_1_252 :
    Nat :=
  Nat.add ec91734_2190_1_206 ec91734_2190_1_171

@[reducible] noncomputable def ec91734_2190_1_253 :
    Nat :=
  ec91734_2190_1_8 ec91734_2190_1_251

@[reducible] noncomputable def ec91734_2190_1_254 :
    Nat :=
  Nat.add ec91734_2190_1_195 ec91734_2190_1_191

@[reducible] noncomputable def ec91734_2190_1_255 :
    Nat :=
  ec91734_2190_1_15 ec91734_2190_1_252

@[reducible] noncomputable def ec91734_2190_1_256 :
    Nat :=
  Nat.add ec91734_2190_1_201 ec91734_2190_1_187

@[reducible] noncomputable def ec91734_2190_1_257 :
    Nat :=
  Nat.add ec91734_2190_1_192 ec91734_2190_1_198

@[reducible] noncomputable def ec91734_2190_1_258 :
    Nat :=
  ec91734_2190_1_17 ec91734_2190_1_254

@[reducible] noncomputable def ec91734_2190_1_259 :
    Nat :=
  ec91734_2190_1_17 ec91734_2190_1_257

@[reducible] noncomputable def ec91734_2190_1_260 :
    Nat :=
  ec91734_2190_1_8 ec91734_2190_1_256

@[reducible] noncomputable def ec91734_2190_1_261 :
    Nat :=
  Nat.add ec91734_2190_1_183 ec91734_2190_1_208

theorem ec91734_2190_1_262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec91734_2190_1_34 (ec91734_2190_1_150 P) ec91734_2190_1_16 (ec91734_2190_1_130 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 84) ec91734_2190_1_34 (ec91734_2190_1_150 P) ec91734_2190_1_16 (ec91734_2190_1_35 P) (ec91734_2190_1_130 P) (ec91734_2190_1_157 P)

@[reducible] noncomputable def ec91734_2190_1_263 :
    Nat :=
  Nat.add ec91734_2190_1_196 ec91734_2190_1_199

@[reducible] noncomputable def ec91734_2190_1_264 :
    Nat :=
  Nat.add ec91734_2190_1_177 ec91734_2190_1_217

@[reducible] noncomputable def ec91734_2190_1_265 :
    Nat :=
  ec91734_2190_1_8 ec91734_2190_1_261

@[reducible] noncomputable def ec91734_2190_1_266 :
    Nat :=
  ec91734_2190_1_7 ec91734_2190_1_264

@[reducible] noncomputable def ec91734_2190_1_267 :
    Nat :=
  ec91734_2190_1_17 ec91734_2190_1_263

@[reducible] noncomputable def ec91734_2190_1_268 :
    Nat :=
  Nat.add ec91734_2190_1_204 ec91734_2190_1_197

@[reducible] noncomputable def ec91734_2190_1_269 :
    Nat :=
  Nat.add ec91734_2190_1_189 ec91734_2190_1_211

@[reducible] noncomputable def ec91734_2190_1_270 :
    Nat :=
  Nat.add ec91734_2190_1_222 ec91734_2190_1_181

@[reducible] noncomputable def ec91734_2190_1_271 :
    Nat :=
  ec91734_2190_1_8 ec91734_2190_1_269

@[reducible] noncomputable def ec91734_2190_1_272 :
    Nat :=
  ec91734_2190_1_8 ec91734_2190_1_268

@[reducible] noncomputable def ec91734_2190_1_273 :
    Nat :=
  Nat.add ec91734_2190_1_165 ec91734_2190_1_230

@[reducible] noncomputable def ec91734_2190_1_274 :
    Nat :=
  ec91734_2190_1_2 ec91734_2190_1_270

@[reducible] noncomputable def ec91734_2190_1_275 :
    Nat :=
  Nat.add ec91734_2190_1_202 ec91734_2190_1_207

@[reducible] noncomputable def ec91734_2190_1_276 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1331521126399)) ec91734_2190_1_273

@[reducible] noncomputable def ec91734_2190_1_277 :
    Nat :=
  ec91734_2190_1_15 ec91734_2190_1_275

@[reducible] noncomputable def ec91734_2190_1_278 :
    Nat :=
  Nat.add ec91734_2190_1_175 ec91734_2190_1_241

@[reducible] noncomputable def ec91734_2190_1_279 :
    Nat :=
  Nat.add ec91734_2190_1_209 ec91734_2190_1_210

@[reducible] noncomputable def ec91734_2190_1_280 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5204147199)) ec91734_2190_1_278

@[reducible] noncomputable def ec91734_2190_1_281 :
    Nat :=
  Nat.add ec91734_2190_1_216 ec91734_2190_1_215

@[reducible] noncomputable def ec91734_2190_1_282 :
    Nat :=
  ec91734_2190_1_7 ec91734_2190_1_281

@[reducible] noncomputable def ec91734_2190_1_283 :
    Nat :=
  Nat.add ec91734_2190_1_176 ec91734_2190_1_243

@[reducible] noncomputable def ec91734_2190_1_284 :
    Nat :=
  Nat.add ec91734_2190_1_219 ec91734_2190_1_221

@[reducible] noncomputable def ec91734_2190_1_286 :
    Nat :=
  Nat.add ec91734_2190_1_213 ec91734_2190_1_228

@[reducible] noncomputable def ec91734_2190_1_287 :
    Nat :=
  ec91734_2190_1_2 ec91734_2190_1_284

@[reducible] noncomputable def ec91734_2190_1_288 :
    Nat :=
  Nat.add ec91734_2190_1_225 ec91734_2190_1_218

@[reducible] noncomputable def ec91734_2190_1_289 :
    Nat :=
  ec91734_2190_1_2 ec91734_2190_1_288

theorem ec91734_2190_1_290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_101 P) (Nat.add ec91734_2190_1_67 ec91734_2190_1_47) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_2190_1_101 P) (ec91734_2190_1_35 P) (ec91734_2190_1_0 P) ec91734_2190_1_67 ec91734_2190_1_47 (ec91734_2190_1_100 P ec91734_2190_1_13 (ec91734_2190_1_35 P) (ec91734_2190_1_50 P) (ec91734_2190_1_102 P)) (ec91734_2190_1_100 P (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec91734_2190_1_173 P)) (ec91734_2190_1_4 P)

@[reducible] noncomputable def ec91734_2190_1_291 :
    Nat :=
  Nat.add ec91734_2190_1_249 ec91734_2190_1_185

@[reducible] noncomputable def ec91734_2190_1_292 :
    Nat :=
  Nat.add ec91734_2190_1_236 ec91734_2190_1_229

@[reducible] noncomputable def ec91734_2190_1_293 :
    Nat :=
  ec91734_2190_1_8 ec91734_2190_1_291

@[reducible] noncomputable def ec91734_2190_1_294 :
    Nat :=
  Nat.add ec91734_2190_1_232 ec91734_2190_1_235

@[reducible] noncomputable def ec91734_2190_1_296 :
    Nat :=
  ec91734_2190_1_7 ec91734_2190_1_292

@[reducible] noncomputable def ec91734_2190_1_297 :
    Nat :=
  Nat.add ec91734_2190_1_233 ec91734_2190_1_238

@[reducible] noncomputable def ec91734_2190_1_298 :
    Nat :=
  Nat.add ec91734_2190_1_240 ec91734_2190_1_234

@[reducible] noncomputable def ec91734_2190_1_299 :
    Nat :=
  ec91734_2190_1_2 ec91734_2190_1_298

@[reducible] noncomputable def ec91734_2190_1_300 :
    Nat :=
  Nat.add ec91734_2190_1_227 ec91734_2190_1_248

@[reducible] noncomputable def ec91734_2190_1_301 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 11299)) ec91734_2190_1_300

@[reducible] noncomputable def ec91734_2190_1_302 :
    Nat :=
  Nat.add ec91734_2190_1_279 ec91734_2190_1_205

@[reducible] noncomputable def ec91734_2190_1_303 :
    Nat :=
  ec91734_2190_1_8 ec91734_2190_1_302

@[reducible] noncomputable def ec91734_2190_1_305 :
    Nat :=
  Nat.add ec91734_2190_1_247 ec91734_2190_1_258

@[reducible] noncomputable def ec91734_2190_1_306 :
    Nat :=
  Nat.add ec91734_2190_1_286 ec91734_2190_1_223

@[reducible] noncomputable def ec91734_2190_1_307 :
    Nat :=
  ec91734_2190_1_7 ec91734_2190_1_306

@[reducible] noncomputable def ec91734_2190_1_308 :
    Nat :=
  Nat.add ec91734_2190_1_294 ec91734_2190_1_226

@[reducible] noncomputable def ec91734_2190_1_309 :
    Nat :=
  Nat.add ec91734_2190_1_267 ec91734_2190_1_260

@[reducible] noncomputable def ec91734_2190_1_310 :
    Nat :=
  ec91734_2190_1_2 ec91734_2190_1_308

@[reducible] noncomputable def ec91734_2190_1_311 :
    Nat :=
  Nat.add ec91734_2190_1_277 ec91734_2190_1_253

@[reducible] noncomputable def ec91734_2190_1_312 :
    Nat :=
  Nat.add ec91734_2190_1_274 ec91734_2190_1_266

@[reducible] noncomputable def ec91734_2190_1_313 :
    Nat :=
  Nat.add ec91734_2190_1_237 ec91734_2190_1_297

@[reducible] noncomputable def ec91734_2190_1_314 :
    Nat :=
  ec91734_2190_1_7 ec91734_2190_1_313

@[reducible] noncomputable def ec91734_2190_1_316 :
    Nat :=
  Nat.add ec91734_2190_1_255 ec91734_2190_1_282

@[reducible] noncomputable def ec91734_2190_1_317 :
    Nat :=
  Nat.add ec91734_2190_1_271 ec91734_2190_1_289

@[reducible] noncomputable def ec91734_2190_1_318 :
    Nat :=
  Nat.add ec91734_2190_1_265 ec91734_2190_1_293

@[reducible] noncomputable def ec91734_2190_1_319 :
    Nat :=
  Nat.add ec91734_2190_1_280 ec91734_2190_1_287

@[reducible] noncomputable def ec91734_2190_1_320 :
    Nat :=
  Nat.add ec91734_2190_1_296 ec91734_2190_1_276

@[reducible] noncomputable def ec91734_2190_1_323 :
    Nat :=
  Nat.add ec91734_2190_1_303 ec91734_2190_1_283

@[reducible] noncomputable def ec91734_2190_1_324 :
    Nat :=
  Nat.add ec91734_2190_1_259 ec91734_2190_1_312

@[reducible] noncomputable def ec91734_2190_1_325 :
    Nat :=
  Nat.add ec91734_2190_1_272 ec91734_2190_1_311

@[reducible] noncomputable def ec91734_2190_1_327 :
    Nat :=
  Nat.add ec91734_2190_1_307 ec91734_2190_1_301

@[reducible] noncomputable def ec91734_2190_1_329 :
    Nat :=
  Nat.add ec91734_2190_1_299 ec91734_2190_1_314

@[reducible] noncomputable def ec91734_2190_1_331 :
    Nat :=
  Nat.add ec91734_2190_1_305 ec91734_2190_1_309

@[reducible] noncomputable def ec91734_2190_1_334 :
    Nat :=
  Nat.add ec91734_2190_1_310 ec91734_2190_1_320

@[reducible] noncomputable def ec91734_2190_1_335 :
    Nat :=
  Nat.add ec91734_2190_1_316 ec91734_2190_1_317

@[reducible] noncomputable def ec91734_2190_1_340 :
    Nat :=
  Nat.add ec91734_2190_1_318 ec91734_2190_1_327

@[reducible] noncomputable def ec91734_2190_1_341 :
    Nat :=
  Nat.add ec91734_2190_1_329 ec91734_2190_1_319

@[reducible] noncomputable def ec91734_2190_1_345 :
    Nat :=
  Nat.add ec91734_2190_1_323 ec91734_2190_1_331

@[reducible] noncomputable def ec91734_2190_1_348 :
    Nat :=
  Nat.add ec91734_2190_1_325 ec91734_2190_1_335

theorem ec91734_2190_1_350 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2190_1_105 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec91734_2190_1_37 ec91734_2190_1_134 (Nat.add ec91734_2190_1_75 ec91734_2190_1_87) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2190_1_105 (nat_lit 0) (ec91734_2190_1_46 ec91734_2190_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec91734_2190_1_147) (ec91734_2190_1_148 ec91734_2190_1_5 ec91734_2190_1_105 ec91734_2190_1_71 ec91734_2190_1_145) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91734_2190_1_147 ec91734_2190_1_75 ec91734_2190_1_87 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91734_2190_1_147 ec91734_2190_1_65 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91734_2190_1_147 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2190_1_38 (nat_lit 0) ec91734_2190_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec91734_2190_1_147) (ec91734_2190_1_146 (nat_lit 1) ec91734_2190_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec91734_2190_1_246) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91734_2190_1_147 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec91734_2190_1_38) ec91734_2190_1_105 ec91734_2190_1_62 ec91734_2190_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_2190_1_147 ec91734_2190_1_38 ec91734_2190_1_52 (nat_lit 1000000) (ec91734_2190_1_148 (nat_lit 1) ec91734_2190_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec91734_2190_1_246)) (ec91734_2190_1_146 ec91734_2190_1_5 ec91734_2190_1_105 ec91734_2190_1_71 ec91734_2190_1_145) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec91734_2190_1_105 ec91734_2190_1_38 Bool.false (nat_lit 1000000) (nat_lit 0) ec91734_2190_1_98)))

theorem ec91734_2190_1_352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2190_1_33 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2190_1_105 (ec91734_2190_1_33 P) ec91734_2190_1_350 (ec91734_2190_1_110 P)

theorem ec91734_2190_1_353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45023156546052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45023156546052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45023156546052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)

theorem ec91734_2190_1_354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45023156546052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45023156546052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45023156546052) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)

theorem ec91734_2190_1_355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45023156546052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45023156546052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45023156546052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)

theorem ec91734_2190_1_356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_160 (ec91734_2190_1_351 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)

theorem ec91734_2190_1_358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec91734_2190_1_357 P u)

theorem ec91734_2190_1_359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2190_1_357 P u)

theorem ec91734_2190_1_360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2190_1_357 P u)

theorem ec91734_2190_1_361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_2190_1_357 P u)

theorem ec91734_2190_1_362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_2190_1_357 P u)

theorem ec91734_2190_1_363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec91734_2190_1_357 P u)

theorem ec91734_2190_1_364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2190_1_357 P u)

theorem ec91734_2190_1_365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_2190_1_357 P u)

theorem ec91734_2190_1_366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2190_1_357 P u)

theorem ec91734_2190_1_367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_2190_1_357 P u)

theorem ec91734_2190_1_368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2190_1_357 P u)

theorem ec91734_2190_1_369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2190_1_1 P) ec91734_2190_1_36) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91734_2190_1_78 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2190_1_33 P) (ec91734_2190_1_1 P) (ec91734_2190_1_352 P) (ec91734_2190_1_10 P))

@[reducible] noncomputable def ec91734_2190_1_370 :
    Nat :=
  Nat.add ec91734_2190_1_324 ec91734_2190_1_340

@[reducible] noncomputable def ec91734_2190_1_371 :
    Nat :=
  Nat.add ec91734_2190_1_334 ec91734_2190_1_341

@[reducible] noncomputable def ec91734_2190_1_372 :
    Nat :=
  Nat.add ec91734_2190_1_345 ec91734_2190_1_348

@[reducible] noncomputable def ec91734_2190_1_373 :
    Nat :=
  Nat.add ec91734_2190_1_371 ec91734_2190_1_370

theorem ec91734_2190_1_374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) ec91734_2190_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_154) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_154 ec91734_2190_1_20 (ec91734_2190_1_349 P u) (ec91734_2190_1_356 P u)

theorem ec91734_2190_1_375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_154 (ec91734_2190_1_349 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_154 ec91734_2190_1_20 (ec91734_2190_1_349 P u) (ec91734_2190_1_356 P u)

theorem ec91734_2190_1_376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_153 (ec91734_2190_1_347 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_153 ec91734_2190_1_25 (ec91734_2190_1_347 P u) (ec91734_2190_1_375 P u)

theorem ec91734_2190_1_377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_151 (ec91734_2190_1_346 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_151 ec91734_2190_1_28 (ec91734_2190_1_346 P u) (ec91734_2190_1_376 P u)

theorem ec91734_2190_1_378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_149 (ec91734_2190_1_344 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_149 ec91734_2190_1_26 (ec91734_2190_1_344 P u) (ec91734_2190_1_377 P u)

theorem ec91734_2190_1_379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) ec91734_2190_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_149) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_149 ec91734_2190_1_26 (ec91734_2190_1_344 P u) (ec91734_2190_1_377 P u)

theorem ec91734_2190_1_380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2190_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_149) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_149 ec91734_2190_1_26 (ec91734_2190_1_344 P u) (ec91734_2190_1_377 P u)

theorem ec91734_2190_1_381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_2190_1_26)) (Nat.mul (nat_lit 6) ec91734_2190_1_231) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_368 P u ec91734_2190_1_26 ec91734_2190_1_231 (nat_lit 6) (ec91734_2190_1_380 P u)

theorem ec91734_2190_1_382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec91734_2190_1_26) (Nat.mul (nat_lit 2) ec91734_2190_1_230) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_367 P u ec91734_2190_1_26 ec91734_2190_1_230 (nat_lit 2) (ec91734_2190_1_379 P u)

theorem ec91734_2190_1_383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2190_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_144) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_144 ec91734_2190_1_19 (ec91734_2190_1_343 P u) (ec91734_2190_1_378 P u)

theorem ec91734_2190_1_384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_144 (ec91734_2190_1_343 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_144 ec91734_2190_1_19 (ec91734_2190_1_343 P u) (ec91734_2190_1_378 P u)

theorem ec91734_2190_1_385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) ec91734_2190_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_144) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_144 ec91734_2190_1_19 (ec91734_2190_1_343 P u) (ec91734_2190_1_378 P u)

theorem ec91734_2190_1_386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2190_1_28) ec91734_2190_1_235 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_2190_1_45 ec91734_2190_1_28)) (Nat.add ec91734_2190_1_232 ec91734_2190_1_235) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_363 P u ec91734_2190_1_45 ec91734_2190_1_28 ec91734_2190_1_232 ec91734_2190_1_235 (ec91734_2190_1_381 P u)

theorem ec91734_2190_1_387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) ec91734_2190_1_20 ec91734_2190_1_238 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_2190_1_44 ec91734_2190_1_20) (Nat.add ec91734_2190_1_233 ec91734_2190_1_238) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_361 P u ec91734_2190_1_44 ec91734_2190_1_20 ec91734_2190_1_233 ec91734_2190_1_238 (ec91734_2190_1_382 P u)

theorem ec91734_2190_1_388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_2190_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_2190_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_240 ec91734_2190_1_234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_362 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_2190_1_20) ec91734_2190_1_28 ec91734_2190_1_240 ec91734_2190_1_234 (ec91734_2190_1_368 P u ec91734_2190_1_20 ec91734_2190_1_239 (nat_lit 6) (ec91734_2190_1_355 P u ec91734_2190_1_154 ec91734_2190_1_20 (ec91734_2190_1_349 P u) (ec91734_2190_1_356 P u))) (ec91734_2190_1_353 P u ec91734_2190_1_151 ec91734_2190_1_28 (ec91734_2190_1_346 P u) (ec91734_2190_1_376 P u))

theorem ec91734_2190_1_389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_240 ec91734_2190_1_234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_388 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

theorem ec91734_2190_1_390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_142 (ec91734_2190_1_342 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_142 ec91734_2190_1_23 (ec91734_2190_1_342 P u) (ec91734_2190_1_384 P u)

theorem ec91734_2190_1_391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) ec91734_2190_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_142) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_142 ec91734_2190_1_23 (ec91734_2190_1_342 P u) (ec91734_2190_1_384 P u)

theorem ec91734_2190_1_392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2190_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_142) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_142 ec91734_2190_1_23 (ec91734_2190_1_342 P u) (ec91734_2190_1_384 P u)

theorem ec91734_2190_1_393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 222167039999)) ec91734_2190_1_298) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_298 Bool.false (nat_lit 222167039999) (ec91734_2190_1_389 P u)

theorem ec91734_2190_1_394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) ec91734_2190_1_107 ec91734_2190_1_218 → @Eq.{1} Real ec91734_2190_1_107 ec91734_2190_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_225 ec91734_2190_1_218) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_362 P u ec91734_2190_1_23 ec91734_2190_1_107 ec91734_2190_1_225 ec91734_2190_1_218 (ec91734_2190_1_392 P u)

theorem ec91734_2190_1_395 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_2190_1_44 ec91734_2190_1_20) (Nat.add ec91734_2190_1_233 ec91734_2190_1_238) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_387 P u (ec91734_2190_1_374 P u)

theorem ec91734_2190_1_396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (ec91734_2190_1_125 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_140) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_140 (ec91734_2190_1_125 P) (ec91734_2190_1_339 P u) (ec91734_2190_1_390 P u)

theorem ec91734_2190_1_397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_125 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_140) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_140 (ec91734_2190_1_125 P) (ec91734_2190_1_339 P u) (ec91734_2190_1_390 P u)

theorem ec91734_2190_1_398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_140 (ec91734_2190_1_339 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_140 (ec91734_2190_1_125 P) (ec91734_2190_1_339 P u) (ec91734_2190_1_390 P u)

theorem ec91734_2190_1_399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_314 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_299 ec91734_2190_1_314) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_359 P u ec91734_2190_1_299 ec91734_2190_1_314 Bool.false Bool.false (ec91734_2190_1_393 P u)

theorem ec91734_2190_1_400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2190_1_125 P))) (Nat.mul (nat_lit 65536) ec91734_2190_1_224) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_368 P u (ec91734_2190_1_125 P) ec91734_2190_1_224 (nat_lit 65536) (ec91734_2190_1_397 P u)

theorem ec91734_2190_1_401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (ec91734_2190_1_55 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_132) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_132 (ec91734_2190_1_55 P) (ec91734_2190_1_338 P u) (ec91734_2190_1_398 P u)

theorem ec91734_2190_1_402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_55 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_132) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_132 (ec91734_2190_1_55 P) (ec91734_2190_1_338 P u) (ec91734_2190_1_398 P u)

theorem ec91734_2190_1_403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_132 (ec91734_2190_1_338 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_132 (ec91734_2190_1_55 P) (ec91734_2190_1_338 P u) (ec91734_2190_1_398 P u)

theorem ec91734_2190_1_404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2190_1_122 P) ec91734_2190_1_58) ec91734_2190_1_248 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2190_1_125 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2190_1_122 P) ec91734_2190_1_58) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_227 ec91734_2190_1_248) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_360 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2190_1_125 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2190_1_122 P) ec91734_2190_1_58) ec91734_2190_1_227 ec91734_2190_1_248 (ec91734_2190_1_400 P u)

theorem ec91734_2190_1_405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (ec91734_2190_1_29 P) ec91734_2190_1_181 → @LE.le.{0} Real Real.instLE (ec91734_2190_1_55 P) (ec91734_2190_1_29 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_222 ec91734_2190_1_181) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_366 P u (ec91734_2190_1_55 P) (ec91734_2190_1_29 P) ec91734_2190_1_222 ec91734_2190_1_181 (ec91734_2190_1_402 P u)

theorem ec91734_2190_1_406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) ec91734_2190_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_131) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_131 ec91734_2190_1_107 (ec91734_2190_1_337 P u) (ec91734_2190_1_403 P u)

theorem ec91734_2190_1_407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_131 (ec91734_2190_1_337 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_131 ec91734_2190_1_107 (ec91734_2190_1_337 P u) (ec91734_2190_1_403 P u)

theorem ec91734_2190_1_408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2190_1_107) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_131) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_131 ec91734_2190_1_107 (ec91734_2190_1_337 P u) (ec91734_2190_1_403 P u)

theorem ec91734_2190_1_409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_2190_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2190_1_25) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_236 ec91734_2190_1_229) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_362 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2190_1_25) ec91734_2190_1_19 ec91734_2190_1_236 ec91734_2190_1_229 (ec91734_2190_1_358 P u ec91734_2190_1_25 ec91734_2190_1_236 (ec91734_2190_1_353 P u ec91734_2190_1_153 ec91734_2190_1_25 (ec91734_2190_1_347 P u) (ec91734_2190_1_375 P u))) (ec91734_2190_1_385 P u)

theorem ec91734_2190_1_410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_236 ec91734_2190_1_229) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_409 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 20))

theorem ec91734_2190_1_411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_2190_1_45 ec91734_2190_1_28)) (Nat.add ec91734_2190_1_232 ec91734_2190_1_235) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_386 P u (ec91734_2190_1_355 P u ec91734_2190_1_151 ec91734_2190_1_28 (ec91734_2190_1_346 P u) (ec91734_2190_1_376 P u))

theorem ec91734_2190_1_412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (ec91734_2190_1_55 P) ec91734_2190_1_221 → @LE.le.{0} Real Real.instLE ec91734_2190_1_107 (ec91734_2190_1_55 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_219 ec91734_2190_1_221) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_366 P u ec91734_2190_1_107 (ec91734_2190_1_55 P) ec91734_2190_1_219 ec91734_2190_1_221 (ec91734_2190_1_408 P u)

theorem ec91734_2190_1_413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (ec91734_2190_1_24 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_129 (ec91734_2190_1_24 P) (ec91734_2190_1_336 P u) (ec91734_2190_1_407 P u)

theorem ec91734_2190_1_414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_24 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_129 (ec91734_2190_1_24 P) (ec91734_2190_1_336 P u) (ec91734_2190_1_407 P u)

theorem ec91734_2190_1_415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_129 (ec91734_2190_1_336 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_129 (ec91734_2190_1_24 P) (ec91734_2190_1_336 P u) (ec91734_2190_1_407 P u)

theorem ec91734_2190_1_416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 740556799)) ec91734_2190_1_292) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_292 Bool.false (nat_lit 740556799) (ec91734_2190_1_410 P u)

theorem ec91734_2190_1_417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) ec91734_2190_1_23 ec91734_2190_1_226 → @Eq.{1} Real ec91734_2190_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_2190_1_45 ec91734_2190_1_28) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_294 ec91734_2190_1_226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_362 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_2190_1_45 ec91734_2190_1_28) ec91734_2190_1_23 ec91734_2190_1_294 ec91734_2190_1_226 (ec91734_2190_1_411 P u)

theorem ec91734_2190_1_418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (ec91734_2190_1_48 P) ec91734_2190_1_215 → @Eq.{1} Real (ec91734_2190_1_48 P) (ec91734_2190_1_24 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_216 ec91734_2190_1_215) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_362 P u (ec91734_2190_1_24 P) (ec91734_2190_1_48 P) ec91734_2190_1_216 ec91734_2190_1_215 (ec91734_2190_1_414 P u)

theorem ec91734_2190_1_419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_2190_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_2190_1_44 ec91734_2190_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_237 ec91734_2190_1_297) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_365 P u ec91734_2190_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_2190_1_44 ec91734_2190_1_20) ec91734_2190_1_237 ec91734_2190_1_297 (ec91734_2190_1_355 P u ec91734_2190_1_153 ec91734_2190_1_25 (ec91734_2190_1_347 P u) (ec91734_2190_1_375 P u)) (ec91734_2190_1_395 P u)

theorem ec91734_2190_1_420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_237 ec91734_2190_1_297) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_419 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 20) (nat_lit 2) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec91734_2190_1_421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_276 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_296 ec91734_2190_1_276) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_359 P u ec91734_2190_1_296 ec91734_2190_1_276 Bool.false Bool.false (ec91734_2190_1_416 P u)

theorem ec91734_2190_1_422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_123 (ec91734_2190_1_333 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_123 (ec91734_2190_1_48 P) (ec91734_2190_1_333 P u) (ec91734_2190_1_415 P u)

theorem ec91734_2190_1_423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_48 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_123) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_123 (ec91734_2190_1_48 P) (ec91734_2190_1_333 P u) (ec91734_2190_1_415 P u)

theorem ec91734_2190_1_424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (ec91734_2190_1_48 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_123) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_123 (ec91734_2190_1_48 P) (ec91734_2190_1_333 P u) (ec91734_2190_1_415 P u)

theorem ec91734_2190_1_425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 740556799)) ec91734_2190_1_313) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_313 Bool.false (nat_lit 740556799) (ec91734_2190_1_420 P u)

theorem ec91734_2190_1_426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2190_1_19) ec91734_2190_1_228 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2190_1_48 P) ec91734_2190_1_19)) (Nat.add ec91734_2190_1_213 ec91734_2190_1_228) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_363 P u (ec91734_2190_1_48 P) ec91734_2190_1_19 ec91734_2190_1_213 ec91734_2190_1_228 (ec91734_2190_1_423 P u)

theorem ec91734_2190_1_427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_118 (ec91734_2190_1_332 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_118 (ec91734_2190_1_57 P) (ec91734_2190_1_332 P u) (ec91734_2190_1_422 P u)

theorem ec91734_2190_1_428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_57 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_118 (ec91734_2190_1_57 P) (ec91734_2190_1_332 P u) (ec91734_2190_1_422 P u)

theorem ec91734_2190_1_429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (ec91734_2190_1_57 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_118 (ec91734_2190_1_57 P) (ec91734_2190_1_332 P u) (ec91734_2190_1_422 P u)

theorem ec91734_2190_1_430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (ec91734_2190_1_3 u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_114 (ec91734_2190_1_3 u) (ec91734_2190_1_330 P u) (ec91734_2190_1_427 P u)

theorem ec91734_2190_1_431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_114 (ec91734_2190_1_330 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_114 (ec91734_2190_1_3 u) (ec91734_2190_1_330 P u) (ec91734_2190_1_427 P u)

theorem ec91734_2190_1_432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_3 u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_114 (ec91734_2190_1_3 u) (ec91734_2190_1_330 P u) (ec91734_2190_1_427 P u)

theorem ec91734_2190_1_433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_57 P)) ec91734_2190_1_210 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2190_1_3 u) (ec91734_2190_1_57 P))) (Nat.add ec91734_2190_1_209 ec91734_2190_1_210) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_363 P u (ec91734_2190_1_3 u) (ec91734_2190_1_57 P) ec91734_2190_1_209 ec91734_2190_1_210 (ec91734_2190_1_432 P u)

theorem ec91734_2190_1_434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (ec91734_2190_1_35 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_112 (ec91734_2190_1_35 P) (ec91734_2190_1_328 P u) (ec91734_2190_1_431 P u)

theorem ec91734_2190_1_435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_112 (ec91734_2190_1_328 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_112 (ec91734_2190_1_35 P) (ec91734_2190_1_328 P u) (ec91734_2190_1_431 P u)

theorem ec91734_2190_1_436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_35 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_112 (ec91734_2190_1_35 P) (ec91734_2190_1_328 P u) (ec91734_2190_1_431 P u)

theorem ec91734_2190_1_437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (ec91734_2190_1_0 P) ec91734_2190_1_171 → @Eq.{1} Real (ec91734_2190_1_35 P) (ec91734_2190_1_0 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_206 ec91734_2190_1_171) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_365 P u (ec91734_2190_1_35 P) (ec91734_2190_1_0 P) ec91734_2190_1_206 ec91734_2190_1_171 (ec91734_2190_1_436 P u)

theorem ec91734_2190_1_438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (ec91734_2190_1_80 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_108) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_108 (ec91734_2190_1_80 P u) (ec91734_2190_1_326 P u) (ec91734_2190_1_435 P u)

theorem ec91734_2190_1_439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_108 (ec91734_2190_1_326 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_108 (ec91734_2190_1_80 P u) (ec91734_2190_1_326 P u) (ec91734_2190_1_435 P u)

theorem ec91734_2190_1_440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_80 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_108) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_108 (ec91734_2190_1_80 P u) (ec91734_2190_1_326 P u) (ec91734_2190_1_435 P u)

theorem ec91734_2190_1_441 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec91734_2190_1_136 P u)) ec91734_2190_1_197 → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec91734_2190_1_136 P u)) (ec91734_2190_1_80 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_204 ec91734_2190_1_197) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_362 P u (ec91734_2190_1_80 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec91734_2190_1_136 P u)) ec91734_2190_1_204 ec91734_2190_1_197 (ec91734_2190_1_440 P u)

theorem ec91734_2190_1_442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (ec91734_2190_1_113 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_104 (ec91734_2190_1_113 P) (ec91734_2190_1_322 P u) (ec91734_2190_1_439 P u)

theorem ec91734_2190_1_443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_113 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_104 (ec91734_2190_1_113 P) (ec91734_2190_1_322 P u) (ec91734_2190_1_439 P u)

theorem ec91734_2190_1_444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_104 (ec91734_2190_1_322 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_104 (ec91734_2190_1_113 P) (ec91734_2190_1_322 P u) (ec91734_2190_1_439 P u)

theorem ec91734_2190_1_445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (ec91734_2190_1_119 P) ec91734_2190_1_187 → @Eq.{1} Real (ec91734_2190_1_119 P) (ec91734_2190_1_113 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_201 ec91734_2190_1_187) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_362 P u (ec91734_2190_1_113 P) (ec91734_2190_1_119 P) ec91734_2190_1_201 ec91734_2190_1_187 (ec91734_2190_1_443 P u)

theorem ec91734_2190_1_446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (ec91734_2190_1_121 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_99 (ec91734_2190_1_121 P) (ec91734_2190_1_321 P u) (ec91734_2190_1_444 P u)

theorem ec91734_2190_1_447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_99 (ec91734_2190_1_321 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_99 (ec91734_2190_1_121 P) (ec91734_2190_1_321 P u) (ec91734_2190_1_444 P u)

theorem ec91734_2190_1_448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_121 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_99 (ec91734_2190_1_121 P) (ec91734_2190_1_321 P u) (ec91734_2190_1_444 P u)

theorem ec91734_2190_1_449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec91734_2190_1_121 P))) (Nat.mul (nat_lit 20) ec91734_2190_1_200) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_368 P u (ec91734_2190_1_121 P) ec91734_2190_1_200 (nat_lit 20) (ec91734_2190_1_448 P u)

theorem ec91734_2190_1_450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) ec91734_2190_1_58 ec91734_2190_1_166 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2190_1_122 P) ec91734_2190_1_58) (Nat.add ec91734_2190_1_200 ec91734_2190_1_166) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_361 P u (ec91734_2190_1_122 P) ec91734_2190_1_58 ec91734_2190_1_200 ec91734_2190_1_166 (ec91734_2190_1_448 P u)

theorem ec91734_2190_1_451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_124 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_92) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_92 (ec91734_2190_1_124 P) (ec91734_2190_1_315 P u) (ec91734_2190_1_447 P u)

theorem ec91734_2190_1_452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (ec91734_2190_1_124 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_92) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_92 (ec91734_2190_1_124 P) (ec91734_2190_1_315 P u) (ec91734_2190_1_447 P u)

theorem ec91734_2190_1_453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_92 (ec91734_2190_1_315 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_92 (ec91734_2190_1_124 P) (ec91734_2190_1_315 P u) (ec91734_2190_1_447 P u)

theorem ec91734_2190_1_454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_2190_1_107 ec91734_2190_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_225 ec91734_2190_1_218) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_394 P u (ec91734_2190_1_406 P u)

theorem ec91734_2190_1_455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_225 ec91734_2190_1_218) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_454 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec91734_2190_1_105 Bool.false (nat_lit 1000000) (nat_lit 1) ec91734_2190_1_98)

theorem ec91734_2190_1_456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_2190_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_2190_1_45 ec91734_2190_1_28) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_294 ec91734_2190_1_226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_417 P u (ec91734_2190_1_391 P u)

theorem ec91734_2190_1_457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_294 ec91734_2190_1_226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_456 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec91734_2190_1_458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (ec91734_2190_1_35 P) ec91734_2190_1_207 → @Eq.{1} Real (ec91734_2190_1_127 P) (ec91734_2190_1_35 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_202 ec91734_2190_1_207) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_365 P u (ec91734_2190_1_127 P) (ec91734_2190_1_35 P) ec91734_2190_1_202 ec91734_2190_1_207 (ec91734_2190_1_449 P u)

theorem ec91734_2190_1_459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (ec91734_2190_1_121 P) ec91734_2190_1_199 → @Eq.{1} Real (ec91734_2190_1_124 P) (ec91734_2190_1_121 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_196 ec91734_2190_1_199) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_365 P u (ec91734_2190_1_124 P) (ec91734_2190_1_121 P) ec91734_2190_1_196 ec91734_2190_1_199 (ec91734_2190_1_451 P u)

theorem ec91734_2190_1_460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_88 (ec91734_2190_1_304 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_88 (ec91734_2190_1_136 P u) (ec91734_2190_1_304 P u) (ec91734_2190_1_453 P u)

theorem ec91734_2190_1_461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_136 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_88 (ec91734_2190_1_136 P u) (ec91734_2190_1_304 P u) (ec91734_2190_1_453 P u)

theorem ec91734_2190_1_462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (ec91734_2190_1_136 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_88 (ec91734_2190_1_136 P u) (ec91734_2190_1_304 P u) (ec91734_2190_1_453 P u)

theorem ec91734_2190_1_463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 222167039999)) ec91734_2190_1_288) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_288 Bool.false (nat_lit 222167039999) (ec91734_2190_1_455 P u)

theorem ec91734_2190_1_464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2190_1_48 P) ec91734_2190_1_19)) (Nat.add ec91734_2190_1_213 ec91734_2190_1_228) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_426 P u (ec91734_2190_1_383 P u)

theorem ec91734_2190_1_465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 222167039999)) ec91734_2190_1_308) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_308 Bool.false (nat_lit 222167039999) (ec91734_2190_1_457 P u)

theorem ec91734_2190_1_466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec91734_2190_1_136 P u)) (Nat.mul (nat_lit 10000) ec91734_2190_1_194) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_367 P u (ec91734_2190_1_136 P u) ec91734_2190_1_194 (nat_lit 10000) (ec91734_2190_1_462 P u)

theorem ec91734_2190_1_467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (ec91734_2190_1_141 P u) ec91734_2190_1_191 → @Eq.{1} Real (ec91734_2190_1_141 P u) (ec91734_2190_1_136 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_195 ec91734_2190_1_191) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_362 P u (ec91734_2190_1_136 P u) (ec91734_2190_1_141 P u) ec91734_2190_1_195 ec91734_2190_1_191 (ec91734_2190_1_461 P u)

theorem ec91734_2190_1_468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (ec91734_2190_1_141 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_82) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_82 (ec91734_2190_1_141 P u) (ec91734_2190_1_295 P) (ec91734_2190_1_460 P u)

theorem ec91734_2190_1_469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_141 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_82) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_82 (ec91734_2190_1_141 P u) (ec91734_2190_1_295 P) (ec91734_2190_1_460 P u)

theorem ec91734_2190_1_470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_82 (ec91734_2190_1_295 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_82 (ec91734_2190_1_141 P u) (ec91734_2190_1_295 P) (ec91734_2190_1_460 P u)

theorem ec91734_2190_1_471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (ec91734_2190_1_125 P) ec91734_2190_1_223 → @Eq.{1} Real (ec91734_2190_1_125 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2190_1_48 P) ec91734_2190_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_286 ec91734_2190_1_223) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_362 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2190_1_48 P) ec91734_2190_1_19) (ec91734_2190_1_125 P) ec91734_2190_1_286 ec91734_2190_1_223 (ec91734_2190_1_464 P u)

theorem ec91734_2190_1_472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (ec91734_2190_1_21 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_79) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_79 (ec91734_2190_1_21 P) (ec91734_2190_1_285 P) (ec91734_2190_1_470 P u)

theorem ec91734_2190_1_473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_79 (ec91734_2190_1_285 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_79 (ec91734_2190_1_21 P) (ec91734_2190_1_285 P) (ec91734_2190_1_470 P u)

theorem ec91734_2190_1_474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_21 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_79) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_79 (ec91734_2190_1_21 P) (ec91734_2190_1_285 P) (ec91734_2190_1_470 P u)

theorem ec91734_2190_1_475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (ec91734_2190_1_124 P) ec91734_2190_1_198 → @LT.lt.{0} Real Real.instLT (ec91734_2190_1_141 P u) (ec91734_2190_1_124 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_192 ec91734_2190_1_198) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_360 P u (ec91734_2190_1_141 P u) (ec91734_2190_1_124 P) ec91734_2190_1_192 ec91734_2190_1_198 (ec91734_2190_1_469 P u)

theorem ec91734_2190_1_476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_320 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_310 ec91734_2190_1_320) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_359 P u ec91734_2190_1_310 ec91734_2190_1_320 Bool.false Bool.false (ec91734_2190_1_465 P u)

theorem ec91734_2190_1_477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE ec91734_2190_1_107 (ec91734_2190_1_55 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_219 ec91734_2190_1_221) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_412 P u (ec91734_2190_1_401 P u)

theorem ec91734_2190_1_478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_21 P))) ec91734_2190_1_189 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_358 P u (ec91734_2190_1_21 P) ec91734_2190_1_189 (ec91734_2190_1_472 P u)

theorem ec91734_2190_1_479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_219 ec91734_2190_1_221) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_477 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec91734_2190_1_105 (ec91734_2190_1_33 P) (ec91734_2190_1_110 P) ec91734_2190_1_350)

theorem ec91734_2190_1_480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_119 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_77) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_77 (ec91734_2190_1_119 P) (ec91734_2190_1_250 P) (ec91734_2190_1_473 P u)

theorem ec91734_2190_1_481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_77 (ec91734_2190_1_250 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_77 (ec91734_2190_1_119 P) (ec91734_2190_1_250 P) (ec91734_2190_1_473 P u)

theorem ec91734_2190_1_482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (ec91734_2190_1_119 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_77) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_77 (ec91734_2190_1_119 P) (ec91734_2190_1_250 P) (ec91734_2190_1_473 P u)

theorem ec91734_2190_1_483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_299 ec91734_2190_1_314) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_399 P u (ec91734_2190_1_425 P u)

theorem ec91734_2190_1_484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (ec91734_2190_1_57 P) ec91734_2190_1_211 → @Eq.{1} Real (ec91734_2190_1_57 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_21 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_189 ec91734_2190_1_211) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_362 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_21 P)) (ec91734_2190_1_57 P) ec91734_2190_1_189 ec91734_2190_1_211 (ec91734_2190_1_478 P u)

theorem ec91734_2190_1_485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 222167039999)) ec91734_2190_1_284) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_284 Bool.false (nat_lit 222167039999) (ec91734_2190_1_479 P u)

theorem ec91734_2190_1_486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (ec91734_2190_1_139 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_73) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_73 (ec91734_2190_1_139 P) (ec91734_2190_1_214 P) (ec91734_2190_1_481 P u)

theorem ec91734_2190_1_487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_139 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_73) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_73 (ec91734_2190_1_139 P) (ec91734_2190_1_214 P) (ec91734_2190_1_481 P u)

theorem ec91734_2190_1_488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_73 (ec91734_2190_1_214 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_73 (ec91734_2190_1_139 P) (ec91734_2190_1_214 P) (ec91734_2190_1_481 P u)

theorem ec91734_2190_1_489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_21 P)) ec91734_2190_1_190 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2190_1_119 P) (ec91734_2190_1_21 P))) (Nat.add ec91734_2190_1_188 ec91734_2190_1_190) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_363 P u (ec91734_2190_1_119 P) (ec91734_2190_1_21 P) ec91734_2190_1_188 ec91734_2190_1_190 (ec91734_2190_1_480 P u)

theorem ec91734_2190_1_490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (ec91734_2190_1_29 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_66) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_66 (ec91734_2190_1_29 P) (ec91734_2190_1_193 P) (ec91734_2190_1_488 P u)

theorem ec91734_2190_1_491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_66 (ec91734_2190_1_193 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_66 (ec91734_2190_1_29 P) (ec91734_2190_1_193 P) (ec91734_2190_1_488 P u)

theorem ec91734_2190_1_492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_29 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_66) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_66 (ec91734_2190_1_29 P) (ec91734_2190_1_193 P) (ec91734_2190_1_488 P u)

theorem ec91734_2190_1_493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (ec91734_2190_1_3 u) ec91734_2190_1_208 → @LE.le.{0} Real Real.instLE (ec91734_2190_1_139 P) (ec91734_2190_1_3 u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_183 ec91734_2190_1_208) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_366 P u (ec91734_2190_1_139 P) (ec91734_2190_1_3 u) ec91734_2190_1_183 ec91734_2190_1_208 (ec91734_2190_1_487 P u)

theorem ec91734_2190_1_494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_319 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_329 ec91734_2190_1_319) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_359 P u ec91734_2190_1_329 ec91734_2190_1_319 Bool.false Bool.false (ec91734_2190_1_483 P u)

theorem ec91734_2190_1_495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec91734_2190_1_29 P))) (Nat.mul (nat_lit 300) ec91734_2190_1_182) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_368 P u (ec91734_2190_1_29 P) ec91734_2190_1_182 (nat_lit 300) (ec91734_2190_1_492 P u)

theorem ec91734_2190_1_496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_56 (ec91734_2190_1_143 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_56 (ec91734_2190_1_97 P) (ec91734_2190_1_143 P) (ec91734_2190_1_491 P u)

theorem ec91734_2190_1_497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_97 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_56) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_56 (ec91734_2190_1_97 P) (ec91734_2190_1_143 P) (ec91734_2190_1_491 P u)

theorem ec91734_2190_1_498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (ec91734_2190_1_97 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_56) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_56 (ec91734_2190_1_97 P) (ec91734_2190_1_143 P) (ec91734_2190_1_491 P u)

theorem ec91734_2190_1_499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_31) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_31 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec91734_2190_1_128 (ec91734_2190_1_496 P u)

theorem ec91734_2190_1_500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_31) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_31 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec91734_2190_1_128 (ec91734_2190_1_496 P u)

theorem ec91734_2190_1_501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_31 ec91734_2190_1_128 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_31 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec91734_2190_1_128 (ec91734_2190_1_496 P u)

theorem ec91734_2190_1_502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (ec91734_2190_1_97 P) ec91734_2190_1_178 → @Eq.{1} Real (ec91734_2190_1_97 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec91734_2190_1_29 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_184 ec91734_2190_1_178) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_362 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec91734_2190_1_29 P)) (ec91734_2190_1_97 P) ec91734_2190_1_184 ec91734_2190_1_178 (ec91734_2190_1_495 P u)

theorem ec91734_2190_1_503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (ec91734_2190_1_24 P) ec91734_2190_1_217 → @LE.le.{0} Real Real.instLE (ec91734_2190_1_97 P) (ec91734_2190_1_24 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_177 ec91734_2190_1_217) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_366 P u (ec91734_2190_1_97 P) (ec91734_2190_1_24 P) ec91734_2190_1_177 ec91734_2190_1_217 (ec91734_2190_1_497 P u)

theorem ec91734_2190_1_504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2190_1_48 P) (ec91734_2190_1_24 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_216 ec91734_2190_1_215) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_418 P u (ec91734_2190_1_424 P u)

theorem ec91734_2190_1_505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_216 ec91734_2190_1_215) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_504 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))

theorem ec91734_2190_1_506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) ec91734_2190_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 ec91734_2190_1_11) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u ec91734_2190_1_11 ec91734_2190_1_91 ec91734_2190_1_72 (ec91734_2190_1_501 P u)

theorem ec91734_2190_1_507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u) ec91734_2190_1_11 ec91734_2190_1_72 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_354 P u ec91734_2190_1_11 ec91734_2190_1_91 ec91734_2190_1_72 (ec91734_2190_1_501 P u)

theorem ec91734_2190_1_508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2190_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 ec91734_2190_1_11) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u ec91734_2190_1_11 ec91734_2190_1_91 ec91734_2190_1_72 (ec91734_2190_1_501 P u)

theorem ec91734_2190_1_509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 387) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 387) ec91734_2190_1_172) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_367 P u (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec91734_2190_1_172 (nat_lit 387) (ec91734_2190_1_499 P u)

theorem ec91734_2190_1_510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) ec91734_2190_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2190_1_160 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_353 P u (nat_lit 1) ec91734_2190_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45023156546052)) (ec91734_2190_1_507 P u)

theorem ec91734_2190_1_511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45023156546052) ec91734_2190_1_160 (ec91734_2190_1_351 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2190_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2190_1_160 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_355 P u (nat_lit 1) ec91734_2190_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45023156546052)) (ec91734_2190_1_507 P u)

theorem ec91734_2190_1_512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 740556799)) ec91734_2190_1_281) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_281 Bool.false (nat_lit 740556799) (ec91734_2190_1_505 P u)

theorem ec91734_2190_1_513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91734_2190_1_91)) (Nat.mul (nat_lit 594) ec91734_2190_1_165) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_368 P u ec91734_2190_1_91 ec91734_2190_1_165 (nat_lit 594) (ec91734_2190_1_508 P u)

theorem ec91734_2190_1_514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2190_1_91) (Nat.mul (nat_lit 100) ec91734_2190_1_168) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_367 P u ec91734_2190_1_91 ec91734_2190_1_168 (nat_lit 100) (ec91734_2190_1_506 P u)

theorem ec91734_2190_1_515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_22 P))) ec91734_2190_1_179 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_358 P u (ec91734_2190_1_22 P) ec91734_2190_1_179 (ec91734_2190_1_509 P u)

theorem ec91734_2190_1_516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) ec91734_2190_1_26 ec91734_2190_1_230 → @Eq.{1} Real ec91734_2190_1_26 ec91734_2190_1_91 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_165 ec91734_2190_1_230) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_362 P u ec91734_2190_1_91 ec91734_2190_1_26 ec91734_2190_1_165 ec91734_2190_1_230 (ec91734_2190_1_508 P u)

theorem ec91734_2190_1_517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91734_2190_1_38) (Nat.mul (nat_lit 1048576) ec91734_2190_1_163) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_367 P u ec91734_2190_1_38 ec91734_2190_1_163 (nat_lit 1048576) (ec91734_2190_1_510 P u)

theorem ec91734_2190_1_518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_2190_1_38)) (Nat.mul (nat_lit 69) ec91734_2190_1_164) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_368 P u ec91734_2190_1_38 ec91734_2190_1_164 (nat_lit 69) (ec91734_2190_1_511 P u)

theorem ec91734_2190_1_519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (ec91734_2190_1_113 P) ec91734_2190_1_203 → @Eq.{1} Real (ec91734_2190_1_113 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_22 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_179 ec91734_2190_1_203) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_362 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_22 P)) (ec91734_2190_1_113 P) ec91734_2190_1_179 ec91734_2190_1_203 (ec91734_2190_1_515 P u)

theorem ec91734_2190_1_520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_2190_1_20) ec91734_2190_1_241 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91734_2190_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_2190_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_175 ec91734_2190_1_241) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_366 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91734_2190_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_2190_1_20) ec91734_2190_1_175 ec91734_2190_1_241 (ec91734_2190_1_513 P u)

theorem ec91734_2190_1_521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2190_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add (nat_lit 0) ec91734_2190_1_163) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_360 P u OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2190_1_38 (nat_lit 0) ec91734_2190_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2190_1_357 P u)) (ec91734_2190_1_510 P u)

theorem ec91734_2190_1_522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add (nat_lit 0) ec91734_2190_1_163) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_521 P u OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec91734_2190_1_523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2190_1_91) ec91734_2190_1_170 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_2190_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2190_1_91) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_167 ec91734_2190_1_170) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_360 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_2190_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2190_1_91) ec91734_2190_1_167 ec91734_2190_1_170 (ec91734_2190_1_518 P u)

theorem ec91734_2190_1_524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 3039872439807)) ec91734_2190_1_169) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_169 Bool.true (nat_lit 3039872439807) (ec91734_2190_1_522 P u)

theorem ec91734_2190_1_525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_243 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_176 ec91734_2190_1_243) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_359 P u ec91734_2190_1_176 ec91734_2190_1_243 Bool.true Bool.true (ec91734_2190_1_524 P u)

theorem ec91734_2190_1_526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2190_1_3 u) (ec91734_2190_1_57 P))) (Nat.add ec91734_2190_1_209 ec91734_2190_1_210) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_433 P u (ec91734_2190_1_428 P u)

theorem ec91734_2190_1_527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91734_2190_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_2190_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_175 ec91734_2190_1_241) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_520 P u (ec91734_2190_1_367 P u ec91734_2190_1_20 ec91734_2190_1_238 (nat_lit 256) (ec91734_2190_1_374 P u))

theorem ec91734_2190_1_528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_175 ec91734_2190_1_241) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_527 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec91734_2190_1_529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2190_1_125 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2190_1_48 P) ec91734_2190_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_286 ec91734_2190_1_223) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_471 P u (ec91734_2190_1_396 P u)

theorem ec91734_2190_1_530 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (ec91734_2190_1_80 P u) ec91734_2190_1_205 → @Eq.{1} Real (ec91734_2190_1_80 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2190_1_3 u) (ec91734_2190_1_57 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_279 ec91734_2190_1_205) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_362 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2190_1_3 u) (ec91734_2190_1_57 P)) (ec91734_2190_1_80 P u) ec91734_2190_1_279 ec91734_2190_1_205 (ec91734_2190_1_526 P u)

theorem ec91734_2190_1_531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 5204147199)) ec91734_2190_1_278) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_278 Bool.false (nat_lit 5204147199) (ec91734_2190_1_528 P u)

theorem ec91734_2190_1_532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_286 ec91734_2190_1_223) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_529 P u ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec91734_2190_1_121 P) (ec91734_2190_1_35 P) Bool.false (nat_lit 1) (nat_lit 20) (ec91734_2190_1_159 P) (@Eq.refl.{1} Bool Bool.true)).2 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8) ec91734_2190_1_30 (ec91734_2190_1_83 P) ec91734_2190_1_109 (ec91734_2190_1_35 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2190_1_60 (nat_lit 0) (ec91734_2190_1_174 P) (ec91734_2190_1_106 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2190_1_152 P Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2190_1_101 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (nat_lit 0) ec91734_2190_1_51 (ec91734_2190_1_106 P) (ec91734_2190_1_212 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2190_1_90 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec91734_2190_1_369 P) (ec91734_2190_1_18 P))) (ec91734_2190_1_290 P))))

theorem ec91734_2190_1_533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_287 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_280 ec91734_2190_1_287) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_359 P u ec91734_2190_1_280 ec91734_2190_1_287 Bool.false Bool.false (ec91734_2190_1_531 P u)

theorem ec91734_2190_1_534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 740556799)) ec91734_2190_1_306) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_306 Bool.false (nat_lit 740556799) (ec91734_2190_1_532 P u)

theorem ec91734_2190_1_535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_2190_1_26 ec91734_2190_1_91 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_165 ec91734_2190_1_230) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_516 P u (ec91734_2190_1_379 P u)

theorem ec91734_2190_1_536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_165 ec91734_2190_1_230) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_535 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec91734_2190_1_537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 1331521126399)) ec91734_2190_1_273) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_273 Bool.false (nat_lit 1331521126399) (ec91734_2190_1_536 P u)

theorem ec91734_2190_1_538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_301 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_307 ec91734_2190_1_301) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_359 P u ec91734_2190_1_307 ec91734_2190_1_301 Bool.false Bool.true (ec91734_2190_1_534 P u)

theorem ec91734_2190_1_539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_2190_1_55 P) (ec91734_2190_1_29 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_222 ec91734_2190_1_181) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_405 P u (ec91734_2190_1_490 P u)

theorem ec91734_2190_1_540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_222 ec91734_2190_1_181) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_539 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91734_2190_1_33 P) (ec91734_2190_1_1 P) (ec91734_2190_1_10 P) (ec91734_2190_1_352 P))

theorem ec91734_2190_1_541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2190_1_127 P) (ec91734_2190_1_35 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_202 ec91734_2190_1_207) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_458 P u (ec91734_2190_1_434 P u)

theorem ec91734_2190_1_542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_202 ec91734_2190_1_207) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_541 P u (ec91734_2190_1_220 P)

theorem ec91734_2190_1_543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 222167039999)) ec91734_2190_1_270) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_270 Bool.false (nat_lit 222167039999) (ec91734_2190_1_540 P u)

theorem ec91734_2190_1_544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 1934)) ec91734_2190_1_275) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_275 Bool.false (nat_lit 1934) (ec91734_2190_1_542 P u)

theorem ec91734_2190_1_545 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_266 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_274 ec91734_2190_1_266) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_359 P u ec91734_2190_1_274 ec91734_2190_1_266 Bool.false Bool.false (ec91734_2190_1_543 P u)

theorem ec91734_2190_1_546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2190_1_57 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_21 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_189 ec91734_2190_1_211) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_484 P u (ec91734_2190_1_429 P u)

theorem ec91734_2190_1_547 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_189 ec91734_2190_1_211) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_546 P u (ec91734_2190_1_27 P).1

theorem ec91734_2190_1_548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_2190_1_97 P) (ec91734_2190_1_24 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_177 ec91734_2190_1_217) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_503 P u (ec91734_2190_1_413 P u)

theorem ec91734_2190_1_549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_253 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_277 ec91734_2190_1_253) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_359 P u ec91734_2190_1_277 ec91734_2190_1_253 Bool.false Bool.false (ec91734_2190_1_544 P u)

theorem ec91734_2190_1_550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 4)) ec91734_2190_1_269) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_269 Bool.false (nat_lit 4) (ec91734_2190_1_547 P u)

theorem ec91734_2190_1_551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_177 ec91734_2190_1_217) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_548 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91734_2190_1_90 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec91734_2190_1_18 P) (ec91734_2190_1_369 P))

theorem ec91734_2190_1_552 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec91734_2190_1_136 P u)) (ec91734_2190_1_80 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_204 ec91734_2190_1_197) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_441 P u (ec91734_2190_1_466 P u)

theorem ec91734_2190_1_553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_204 ec91734_2190_1_197) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_552 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91734_2190_1_136 P u) (ec91734_2190_1_76 P u) Bool.false (nat_lit 1) (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec91734_2190_1_76 P u) ec91734_2190_1_94 Bool.false (nat_lit 1) (nat_lit 10000) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec91734_2190_1_89 Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000)))))

theorem ec91734_2190_1_554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_289 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_271 ec91734_2190_1_289) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_359 P u ec91734_2190_1_271 ec91734_2190_1_289 Bool.false Bool.false (ec91734_2190_1_550 P u)

theorem ec91734_2190_1_555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2190_1_124 P) (ec91734_2190_1_121 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_196 ec91734_2190_1_199) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_459 P u (ec91734_2190_1_446 P u)

theorem ec91734_2190_1_556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_196 ec91734_2190_1_199) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_555 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91734_2190_1_117 P)).2

theorem ec91734_2190_1_557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 740556799)) ec91734_2190_1_264) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_264 Bool.false (nat_lit 740556799) (ec91734_2190_1_551 P u)

theorem ec91734_2190_1_558 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_2190_1_139 P) (ec91734_2190_1_3 u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_183 ec91734_2190_1_208) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_493 P u (ec91734_2190_1_430 P u)

theorem ec91734_2190_1_560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 4)) ec91734_2190_1_268) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_268 Bool.false (nat_lit 4) (ec91734_2190_1_553 P u)

theorem ec91734_2190_1_561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 49999)) ec91734_2190_1_263) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_263 Bool.false (nat_lit 49999) (ec91734_2190_1_556 P u)

theorem ec91734_2190_1_563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_311 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_272 ec91734_2190_1_311) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_359 P u ec91734_2190_1_272 ec91734_2190_1_311 Bool.false Bool.false (ec91734_2190_1_560 P u)

theorem ec91734_2190_1_564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_260 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_267 ec91734_2190_1_260) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_359 P u ec91734_2190_1_267 ec91734_2190_1_260 Bool.false Bool.false (ec91734_2190_1_561 P u)

theorem ec91734_2190_1_566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2190_1_119 P) (ec91734_2190_1_113 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_201 ec91734_2190_1_187) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_445 P u (ec91734_2190_1_482 P u)

theorem ec91734_2190_1_567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_201 ec91734_2190_1_187) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_566 P u (ec91734_2190_1_116 P).2

theorem ec91734_2190_1_568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (ec91734_2190_1_141 P u) (ec91734_2190_1_124 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_192 ec91734_2190_1_198) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_475 P u (ec91734_2190_1_452 P u)

theorem ec91734_2190_1_569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 4)) ec91734_2190_1_256) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_256 Bool.false (nat_lit 4) (ec91734_2190_1_567 P u)

theorem ec91734_2190_1_570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2190_1_35 P) (ec91734_2190_1_0 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_206 ec91734_2190_1_171) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_437 P u (ec91734_2190_1_500 P u)

theorem ec91734_2190_1_571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_206 ec91734_2190_1_171) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_570 P u (ec91734_2190_1_4 P)

theorem ec91734_2190_1_572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2190_1_141 P u) (ec91734_2190_1_136 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_195 ec91734_2190_1_191) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_467 P u (ec91734_2190_1_468 P u)

theorem ec91734_2190_1_573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_195 ec91734_2190_1_191) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_572 P u (ec91734_2190_1_138 P u).2

theorem ec91734_2190_1_574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 1934)) ec91734_2190_1_252) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_252 Bool.false (nat_lit 1934) (ec91734_2190_1_571 P u)

theorem ec91734_2190_1_575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 49999)) ec91734_2190_1_254) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_254 Bool.false (nat_lit 49999) (ec91734_2190_1_573 P u)

theorem ec91734_2190_1_576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_282 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_255 ec91734_2190_1_282) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_359 P u ec91734_2190_1_255 ec91734_2190_1_282 Bool.false Bool.false (ec91734_2190_1_574 P u)

theorem ec91734_2190_1_577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2190_1_119 P) (ec91734_2190_1_21 P))) (Nat.add ec91734_2190_1_188 ec91734_2190_1_190) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_489 P u (ec91734_2190_1_474 P u)

theorem ec91734_2190_1_578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2190_1_113 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2190_1_22 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_179 ec91734_2190_1_203) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_519 P u (ec91734_2190_1_442 P u)

theorem ec91734_2190_1_579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_179 ec91734_2190_1_203) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_578 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91734_2190_1_113 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 387) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec91734_2190_1_95 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 387) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec91734_2190_1_84 Bool.false (nat_lit 387) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 387)))))

theorem ec91734_2190_1_580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (ec91734_2190_1_139 P) ec91734_2190_1_185 → @Eq.{1} Real (ec91734_2190_1_139 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2190_1_119 P) (ec91734_2190_1_21 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_249 ec91734_2190_1_185) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_362 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2190_1_119 P) (ec91734_2190_1_21 P)) (ec91734_2190_1_139 P) ec91734_2190_1_249 ec91734_2190_1_185 (ec91734_2190_1_577 P u)

theorem ec91734_2190_1_581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 4)) ec91734_2190_1_251) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_251 Bool.false (nat_lit 4) (ec91734_2190_1_579 P u)

theorem ec91734_2190_1_582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_296 ec91734_2190_1_276) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_421 P u (ec91734_2190_1_537 P u)

theorem ec91734_2190_1_583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2190_1_357 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2190_1_122 P) ec91734_2190_1_58) (Nat.add ec91734_2190_1_200 ec91734_2190_1_166) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_450 P u (ec91734_2190_1_517 P u)

theorem ec91734_2190_1_584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2190_1_80 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2190_1_3 u) (ec91734_2190_1_57 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_279 ec91734_2190_1_205) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_530 P u (ec91734_2190_1_438 P u)

theorem ec91734_2190_1_588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2190_1_97 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec91734_2190_1_29 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_184 ec91734_2190_1_178) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_502 P u (ec91734_2190_1_498 P u)

theorem ec91734_2190_1_589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_184 ec91734_2190_1_178) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_588 P u (ec91734_2190_1_78 P).2.1

theorem ec91734_2190_1_590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 740556799)) ec91734_2190_1_245) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_245 Bool.false (nat_lit 740556799) (ec91734_2190_1_589 P u)

theorem ec91734_2190_1_591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_258 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_247 ec91734_2190_1_258) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_359 P u ec91734_2190_1_247 ec91734_2190_1_258 Bool.false Bool.false (ec91734_2190_1_590 P u)

theorem ec91734_2190_1_592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_2190_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2190_1_91) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_167 ec91734_2190_1_170) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_523 P u (ec91734_2190_1_514 P u)

theorem ec91734_2190_1_593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_167 ec91734_2190_1_170) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_592 P u OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec91734_2190_1_594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_280 ec91734_2190_1_287) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_533 P u (ec91734_2190_1_485 P u)

theorem ec91734_2190_1_595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 44227845631)) ec91734_2190_1_242) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_242 Bool.true (nat_lit 44227845631) (ec91734_2190_1_593 P u)

theorem ec91734_2190_1_596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2190_1_125 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2190_1_122 P) ec91734_2190_1_58) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_227 ec91734_2190_1_248) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_404 P u (ec91734_2190_1_583 P u)

theorem ec91734_2190_1_597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_227 ec91734_2190_1_248) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_596 P u ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91734_2190_1_121 P)).2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 84) ec91734_2190_1_34 (ec91734_2190_1_150 P) (Nat.add ec91734_2190_1_74 ec91734_2190_1_86) (ec91734_2190_1_121 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2190_1_41 (nat_lit 1)) (nat_lit 0) (ec91734_2190_1_156 P (nat_lit 1) (ec91734_2190_1_121 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec91734_2190_1_262 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2190_1_155 P)) (nat_lit 19) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2190_1_155 P) ec91734_2190_1_74 ec91734_2190_1_86 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2190_1_155 P) (ec91734_2190_1_35 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2190_1_68 (nat_lit 0) (ec91734_2190_1_158 P ec91734_2190_1_16 (ec91734_2190_1_35 P) (ec91734_2190_1_130 P) (ec91734_2190_1_157 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91734_2190_1_155 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8) ec91734_2190_1_30 (ec91734_2190_1_83 P) ec91734_2190_1_109 (ec91734_2190_1_35 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2190_1_60 (nat_lit 0) (ec91734_2190_1_174 P) (ec91734_2190_1_106 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec91734_2190_1_152 P Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2190_1_101 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (nat_lit 0) ec91734_2190_1_51 (ec91734_2190_1_106 P) (ec91734_2190_1_212 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2190_1_90 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec91734_2190_1_1 P) ec91734_2190_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1 (ec91734_2190_1_18 P))) (ec91734_2190_1_290 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_2190_1_155 P) (ec91734_2190_1_127 P) (ec91734_2190_1_35 P) ec91734_2190_1_61 ec91734_2190_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2190_1_155 P) (ec91734_2190_1_121 P) ec91734_2190_1_53 (nat_lit 20) (ec91734_2190_1_158 P (nat_lit 1) (ec91734_2190_1_121 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec91734_2190_1_262 P))) (ec91734_2190_1_156 P ec91734_2190_1_16 (ec91734_2190_1_35 P) (ec91734_2190_1_130 P) (ec91734_2190_1_157 P)) (ec91734_2190_1_220 P)))))

theorem ec91734_2190_1_598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 11299)) ec91734_2190_1_300) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_300 Bool.true (nat_lit 11299) (ec91734_2190_1_597 P u)

theorem ec91734_2190_1_599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_271 ec91734_2190_1_289) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_554 P u (ec91734_2190_1_463 P u)

theorem ec91734_2190_1_600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_310 ec91734_2190_1_320) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_476 P u (ec91734_2190_1_582 P u)

theorem ec91734_2190_1_601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2190_1_139 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2190_1_119 P) (ec91734_2190_1_21 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_249 ec91734_2190_1_185) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_580 P u (ec91734_2190_1_486 P u)

theorem ec91734_2190_1_602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_341 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_334 ec91734_2190_1_341) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_359 P u ec91734_2190_1_334 ec91734_2190_1_341 Bool.false Bool.false (ec91734_2190_1_600 P u)

theorem ec91734_2190_1_603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_249 ec91734_2190_1_185) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_601 P u ((ec91734_2190_1_126 P).2.2.2.2.2.2.2.2.2.2.1 (ec91734_2190_1_244 P))

theorem ec91734_2190_1_604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.mul (Nat.succ (nat_lit 4)) ec91734_2190_1_291) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_364 P u ec91734_2190_1_291 Bool.false (nat_lit 4) (ec91734_2190_1_603 P u)

theorem ec91734_2190_1_605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_255 ec91734_2190_1_282) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_576 P u (ec91734_2190_1_512 P u)

theorem ec91734_2190_1_606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_317 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_316 ec91734_2190_1_317) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_359 P u ec91734_2190_1_316 ec91734_2190_1_317 Bool.false Bool.false (ec91734_2190_1_605 P u)

theorem ec91734_2190_1_607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_274 ec91734_2190_1_266) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_545 P u (ec91734_2190_1_557 P u)

theorem ec91734_2190_1_608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_329 ec91734_2190_1_319) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_494 P u (ec91734_2190_1_594 P u)

theorem ec91734_2190_1_609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_267 ec91734_2190_1_260) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_564 P u (ec91734_2190_1_569 P u)

theorem ec91734_2190_1_610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_277 ec91734_2190_1_253) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_549 P u (ec91734_2190_1_581 P u)

theorem ec91734_2190_1_611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_176 ec91734_2190_1_243) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_525 P u (ec91734_2190_1_595 P u)

theorem ec91734_2190_1_612 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_307 ec91734_2190_1_301) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_538 P u (ec91734_2190_1_598 P u)

theorem ec91734_2190_1_613 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_247 ec91734_2190_1_258) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_591 P u (ec91734_2190_1_575 P u)

theorem ec91734_2190_1_614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_309 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_305 ec91734_2190_1_309) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_359 P u ec91734_2190_1_305 ec91734_2190_1_309 Bool.false Bool.false (ec91734_2190_1_613 P u)

theorem ec91734_2190_1_617 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_272 ec91734_2190_1_311) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_563 P u (ec91734_2190_1_610 P u)

theorem ec91734_2190_1_618 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_335 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_325 ec91734_2190_1_335) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_359 P u ec91734_2190_1_325 ec91734_2190_1_335 Bool.false Bool.false (ec91734_2190_1_617 P u)

theorem ec91734_2190_1_619 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_316 ec91734_2190_1_317) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_606 P u (ec91734_2190_1_599 P u)

theorem ec91734_2190_1_622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_334 ec91734_2190_1_341) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_602 P u (ec91734_2190_1_608 P u)

theorem ec91734_2190_1_623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) ec91734_2190_1_370 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_371 ec91734_2190_1_370) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_359 P u ec91734_2190_1_371 ec91734_2190_1_370 Bool.false Bool.true (ec91734_2190_1_622 P u)

theorem ec91734_2190_1_624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_305 ec91734_2190_1_309) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_614 P u (ec91734_2190_1_609 P u)

theorem ec91734_2190_1_626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add ec91734_2190_1_325 ec91734_2190_1_335) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_618 P u (ec91734_2190_1_619 P u)

theorem ec91734_2190_1_631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2190_1_357 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2190_1_359 P u

theorem ec91734_2311_1_10 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

theorem ec91734_2311_1_35 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Even.{0} Nat instAddNat n → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2311_1_2 P) n)) (@LT.lt.{0} Real Real.instLT (ec91734_2311_1_2 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2311_1_2 P) n)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec91734_2311_1_2 P)

theorem ec91734_2311_1_62 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2311_1_2 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2311_1_2 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2311_1_2 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2311_1_2 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2311_1_2 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2311_1_2 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2311_1_2 P) → @LE.le.{0} Real Real.instLE (ec91734_2311_1_2 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2311_1_2 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec91734_2311_1_2 P)

theorem ec91734_2311_1_73 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale y (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2311_1_66 P) y) (ec91734_2311_1_66 P) s n d :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec91734_2311_1_66 P)

@[reducible] noncomputable def ec91734_2311_1_361 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2311_1_355

@[reducible] noncomputable def ec91734_2311_1_364 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2311_1_355

@[reducible] noncomputable def ec91734_2311_1_375 :
    Nat :=
  ec91734_2311_1_361 (nat_lit 1)

@[reducible] noncomputable def ec91734_2311_1_386 :
    Nat :=
  ec91734_2311_1_361 ec91734_2311_1_5

theorem ec91734_2311_1_397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec91734_2311_1_341) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec91734_2311_1_341 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

@[reducible] noncomputable def ec91734_2311_1_420 :
    Nat :=
  ec91734_2311_1_361 ec91734_2311_1_99

@[reducible] noncomputable def ec91734_2311_1_422 :
    Nat :=
  ec91734_2311_1_364 ec91734_2311_1_99

@[reducible] noncomputable def ec91734_2311_1_436 :
    Nat :=
  ec91734_2311_1_364 ec91734_2311_1_165

theorem ec91734_2311_1_444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91734_2311_1_435 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91734_2311_1_435 P))) (ec91734_2311_1_435 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91734_2311_1_435 P)

theorem ec91734_2311_1_446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91734_2311_1_435 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91734_2311_1_444 P).1

@[reducible] noncomputable def ec91734_2311_1_450 :
    Nat :=
  ec91734_2311_1_364 ec91734_2311_1_214

@[reducible] noncomputable def ec91734_2311_1_461 :
    Nat :=
  ec91734_2311_1_364 ec91734_2311_1_277

@[reducible] noncomputable def ec91734_2311_1_469 :
    Nat :=
  Nat.mul (nat_lit 15) ec91734_2311_1_450

theorem ec91734_2311_1_554 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_2311_1_68 ec91734_2311_1_487 ec91734_2311_1_68 ec91734_2311_1_487 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec91734_2311_1_68 ec91734_2311_1_487

theorem ec91734_2311_1_556 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_2311_1_68 ec91734_2311_1_487 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec91734_2311_1_68 ec91734_2311_1_487) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2311_1_68 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec91734_2311_1_68 ec91734_2311_1_487

theorem ec91734_2311_1_557 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_2311_1_68 ec91734_2311_1_487 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec91734_2311_1_68 ec91734_2311_1_487) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2311_1_68 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec91734_2311_1_68 ec91734_2311_1_487

@[reducible] noncomputable def ec91734_2311_1_660 :
    Nat :=
  Nat.add ec91734_2311_1_420 ec91734_2311_1_436

@[reducible] noncomputable def ec91734_2311_1_681 :
    Nat :=
  ec91734_2311_1_18 ec91734_2311_1_660

@[reducible] noncomputable def ec91734_2311_1_717 :
    Nat :=
  Nat.add ec91734_2311_1_461 ec91734_2311_1_469

@[reducible] noncomputable def ec91734_2311_1_769 :
    Nat :=
  Nat.add ec91734_2311_1_386 ec91734_2311_1_717

@[reducible] noncomputable def ec91734_2311_1_772 :
    Nat :=
  ec91734_2311_1_3 ec91734_2311_1_769

theorem ec91734_2311_1_818 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_2311_1_68 ec91734_2311_1_487 ec91734_2311_1_6 ec91734_2311_1_205 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec91734_2311_1_68 ec91734_2311_1_487 ec91734_2311_1_6 ec91734_2311_1_368 ec91734_2311_1_205 ec91734_2311_1_554

theorem ec91734_2311_1_900 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P) ec91734_2311_1_355 (ec91734_2311_1_891 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P)

theorem ec91734_2311_1_901 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7052924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7052924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7052924) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P)

theorem ec91734_2311_1_904 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7052924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7052924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7052924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2311_1_355 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P)

theorem ec91734_2311_1_905 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7052924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7052924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7052924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2311_1_355 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P)

theorem ec91734_2311_1_907 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_903 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_903 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2311_1_903 P)

theorem ec91734_2311_1_910 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2311_1_903 P)

theorem ec91734_2311_1_912 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_903 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2311_1_903 P)

theorem ec91734_2311_1_953 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11954860472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11954860472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11954860472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2311_1_468 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)

theorem ec91734_2311_1_954 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11954860472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11954860472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11954860472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2311_1_468 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)

theorem ec91734_2311_1_956 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11954860472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11954860472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11954860472) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 11954860472) ec91734_2311_1_468 (ec91734_2311_1_947 P u)

theorem ec91734_2311_1_957 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_2311_1_955 P u)

theorem ec91734_2311_1_958 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2311_1_955 P u)

theorem ec91734_2311_1_959 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2311_1_955 P u)

theorem ec91734_2311_1_960 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_2311_1_955 P u)

theorem ec91734_2311_1_961 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2311_1_955 P u)

theorem ec91734_2311_1_962 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2311_1_955 P u) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2311_1_955 P u)

theorem ec91734_2311_1_963 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2311_1_955 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_2311_1_955 P u)

theorem ec91734_2311_1_983 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P) ec91734_2311_1_333 (ec91734_2311_1_884 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_901 P ec91734_2311_1_333 ec91734_2311_1_44 (ec91734_2311_1_884 P) (ec91734_2311_1_900 P)

theorem ec91734_2311_1_992 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P) ec91734_2311_1_319 (ec91734_2311_1_874 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_901 P ec91734_2311_1_319 ec91734_2311_1_37 (ec91734_2311_1_874 P) (ec91734_2311_1_983 P)

theorem ec91734_2311_1_994 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P) ec91734_2311_1_306 (ec91734_2311_1_865 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_901 P ec91734_2311_1_306 ec91734_2311_1_45 (ec91734_2311_1_865 P) (ec91734_2311_1_992 P)

theorem ec91734_2311_1_996 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P) ec91734_2311_1_289 (ec91734_2311_1_855 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_901 P ec91734_2311_1_289 ec91734_2311_1_43 (ec91734_2311_1_855 P) (ec91734_2311_1_994 P)

theorem ec91734_2311_1_998 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P) ec91734_2311_1_277 (ec91734_2311_1_824 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_901 P ec91734_2311_1_277 (ec91734_2311_1_339 P) (ec91734_2311_1_824 P) (ec91734_2311_1_996 P)

theorem ec91734_2311_1_1001 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P) ec91734_2311_1_214 (ec91734_2311_1_771 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_901 P ec91734_2311_1_214 ec91734_2311_1_330 (ec91734_2311_1_771 P) (ec91734_2311_1_998 P)

theorem ec91734_2311_1_1003 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P)) (ec91734_2311_1_69 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2311_1_355 ec91734_2311_1_165) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_905 P ec91734_2311_1_165 (ec91734_2311_1_69 P) (ec91734_2311_1_741 P) (ec91734_2311_1_1001 P)

theorem ec91734_2311_1_1004 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P) ec91734_2311_1_165 (ec91734_2311_1_741 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_901 P ec91734_2311_1_165 (ec91734_2311_1_69 P) (ec91734_2311_1_741 P) (ec91734_2311_1_1001 P)

theorem ec91734_2311_1_1006 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P) ec91734_2311_1_99 (ec91734_2311_1_693 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_901 P ec91734_2311_1_99 (ec91734_2311_1_102 P) (ec91734_2311_1_693 P) (ec91734_2311_1_1004 P)

theorem ec91734_2311_1_1008 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P) ec91734_2311_1_46 (ec91734_2311_1_632 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_901 P ec91734_2311_1_46 ec91734_2311_1_77 (ec91734_2311_1_632 P) (ec91734_2311_1_1006 P)

theorem ec91734_2311_1_1009 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7052924) ec91734_2311_1_355 (ec91734_2311_1_891 P) ec91734_2311_1_5 ec91734_2311_1_432 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2311_1_901 P ec91734_2311_1_5 (ec91734_2311_1_344 P) ec91734_2311_1_432 (ec91734_2311_1_1008 P)

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


