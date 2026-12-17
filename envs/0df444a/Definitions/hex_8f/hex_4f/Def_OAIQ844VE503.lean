-- Prove2me | Definitions.hex_8f.hex_4f.Def_OAIQ844VE503
-- name    : OAIQ844VE503
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T03:19:43.646669+00:00
-- url     : https://prove2.me/theorems/8f4f7992-3c8e-5d0e-b183-c0c13e103f37
-- title:
--   Definitions bundle OAIQ844VE503 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 265 declarations of OpenAI's Lean: 161 definitions and 104 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_151`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_153`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_155`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_156`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_157`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_158`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_159`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_160`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_161`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_163`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_165`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_166`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_167`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_168`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_169`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_170`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_171`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_172`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_173`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_174`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_175`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_176`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_178`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_179`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_180`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_182`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_184`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_186`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_187`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_188`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_189`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_190`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_191`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_192`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_198`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_199`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_201` and 121 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE496`, `OAIQ844VE497`, `OAIQ844VE498`, `OAIQ844VE499` and `OAIQ844VE501` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE510`, `OAIQ844VE511` and `OAIQ844VE514`.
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
import Definitions.hex_12.hex_52.Def_OAIQ844VE496
import Definitions.hex_c5.hex_4c.Def_OAIQ844VE497
import Definitions.hex_c0.hex_82.Def_OAIQ844VE498
import Definitions.hex_92.hex_c6.Def_OAIQ844VE499
import Definitions.hex_d1.hex_ea.Def_OAIQ844VE501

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
@[reducible] noncomputable def ec85815_5068_1_151 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_152 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_153 :
    Nat :=
  ec85815_5068_1_152 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_154 :
    Nat :=
  ec85815_5068_1_151 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_155 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec85815_5068_1_153

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_156 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_3

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_157 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_3

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_158 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_5068_1_154

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_159 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_5068_1_153

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_160 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_26

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_161 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_26

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_163 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2638720045542)) ec85815_5068_1_159

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_165 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_42

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_166 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_5068_1_161

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_167 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_42

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_168 :
    Nat :=
  Nat.mul (nat_lit 594) ec85815_5068_1_160

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_169 :
    Nat :=
  Nat.mul (nat_lit 230) ec85815_5068_1_165

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_170 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_55

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_171 :
    Nat :=
  Nat.mul (nat_lit 7) ec85815_5068_1_167

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_172 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_55

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_173 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_61

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_174 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_61

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_175 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_69

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_176 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_69

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_178 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_72

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_179 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_72

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_180 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_74

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_182 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_74

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_184 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_80

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_186 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_80

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_187 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_89

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_188 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_89

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_189 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_99

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_190 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_5068_1_187

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_191 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_99

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_192 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_103

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_193 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_103

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_198 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_108

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_199 :
    Nat :=
  Nat.mul (nat_lit 5) ec85815_5068_1_193

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_201 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_108

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_202 :
    Nat :=
  Nat.mul (nat_lit 4) ec85815_5068_1_192

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_204 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_111

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_205 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_111

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_207 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_113

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_208 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_113

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_209 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_115

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_210 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_115

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_211 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_118

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_212 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_118

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_213 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_121

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_214 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_121

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_215 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_124

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_216 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_124

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_217 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_126

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_218 :
    Nat :=
  Nat.mul (nat_lit 3) ec85815_5068_1_215

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_219 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_126

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_221 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_5068_1_217

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_222 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_128

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_223 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_128

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_224 :
    Nat :=
  Nat.mul (nat_lit 1) ec85815_5068_1_219

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_225 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_129

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_226 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_129

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_227 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_5068_1_222

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_228 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_5068_1_223

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_229 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_133

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_230 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_133

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_231 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_141

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_232 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_141

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_233 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_146

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_234 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_146

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_235 :
    Nat :=
  ec85815_5068_1_151 ec85815_5068_1_148

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_236 :
    Nat :=
  ec85815_5068_1_152 ec85815_5068_1_148

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_241 :
    Nat :=
  Nat.add ec85815_5068_1_158 ec85815_5068_1_166

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_242 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38436837946)) ec85815_5068_1_241

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_244 :
    Nat :=
  Nat.add ec85815_5068_1_170 ec85815_5068_1_173

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_247 :
    Nat :=
  Nat.add ec85815_5068_1_186 ec85815_5068_1_155

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_248 :
    Nat :=
  ec85815_5068_1_9 ec85815_5068_1_244

omit hf hc in
theorem ec85815_5068_1_252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_5068_1_18 (ec85815_5068_1_243 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec85815_5068_1_18 (ec85815_5068_1_243 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_18 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec85815_5068_1_18 (ec85815_5068_1_243 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_253 :
    Nat :=
  Nat.add ec85815_5068_1_169 ec85815_5068_1_188

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_254 :
    Nat :=
  Nat.add ec85815_5068_1_174 ec85815_5068_1_184

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_255 :
    Nat :=
  Nat.add ec85815_5068_1_178 ec85815_5068_1_180

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_256 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 838860799)) ec85815_5068_1_253

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_257 :
    Nat :=
  ec85815_5068_1_9 ec85815_5068_1_254

omit hf hc in
theorem ec85815_5068_1_258 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real (@Preorder.toLT.{0} Real Real.instPreorder) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ @LT.lt.trans_le.{0} Real Real.instPreorder (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5068_1_117 P) f (Real.exp_pos (ec85815_5068_1_116 P)) (@And.left (@LE.le.{0} Real Real.instLE (ec85815_5068_1_117 P) f) (@LE.le.{0} Real Real.instLE f (ec85815_5068_1_102 P)) hf)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_259 :
    Nat :=
  Nat.add ec85815_5068_1_192 ec85815_5068_1_172

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_260 :
    Nat :=
  ec85815_5068_1_9 ec85815_5068_1_259

omit hf hc in
theorem ec85815_5068_1_261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_5068_1_20) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ (ec85815_5068_1_64 f).1 (ec85815_5068_1_258 P f hf)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_262 :
    Nat :=
  Nat.add ec85815_5068_1_160 ec85815_5068_1_219

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_263 :
    Nat :=
  Nat.add ec85815_5068_1_221 ec85815_5068_1_157

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_264 :
    Nat :=
  Nat.add ec85815_5068_1_216 ec85815_5068_1_167

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_265 :
    Nat :=
  Nat.add ec85815_5068_1_227 ec85815_5068_1_156

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_266 :
    Nat :=
  Nat.add ec85815_5068_1_182 ec85815_5068_1_208

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_267 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 192937894399)) ec85815_5068_1_264

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_268 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1157627110399)) ec85815_5068_1_262

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_269 :
    Nat :=
  Nat.add ec85815_5068_1_202 ec85815_5068_1_189

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_270 :
    Nat :=
  ec85815_5068_1_9 ec85815_5068_1_266

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_271 :
    Nat :=
  ec85815_5068_1_7 ec85815_5068_1_265

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_272 :
    Nat :=
  Nat.add ec85815_5068_1_168 ec85815_5068_1_228

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_273 :
    Nat :=
  ec85815_5068_1_9 ec85815_5068_1_269

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_274 :
    Nat :=
  Nat.add ec85815_5068_1_225 ec85815_5068_1_171

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_275 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4521980949)) ec85815_5068_1_272

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_276 :
    Nat :=
  Nat.add ec85815_5068_1_201 ec85815_5068_1_205

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_277 :
    Nat :=
  Nat.add ec85815_5068_1_204 ec85815_5068_1_199

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_278 :
    Nat :=
  ec85815_5068_1_9 ec85815_5068_1_274

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_279 :
    Nat :=
  ec85815_5068_1_9 ec85815_5068_1_277

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_280 :
    Nat :=
  Nat.add ec85815_5068_1_231 ec85815_5068_1_176

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_281 :
    Nat :=
  ec85815_5068_1_9 ec85815_5068_1_280

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_282 :
    Nat :=
  Nat.add ec85815_5068_1_214 ec85815_5068_1_207

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_283 :
    Nat :=
  Nat.add ec85815_5068_1_210 ec85815_5068_1_211

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_284 :
    Nat :=
  ec85815_5068_1_9 ec85815_5068_1_282

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_285 :
    Nat :=
  Nat.add ec85815_5068_1_209 ec85815_5068_1_218

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_286 :
    Nat :=
  Nat.add ec85815_5068_1_191 ec85815_5068_1_235

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_287 :
    Nat :=
  Nat.add ec85815_5068_1_163 ec85815_5068_1_242

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_288 :
    Nat :=
  ec85815_5068_1_9 ec85815_5068_1_285

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_289 :
    Nat :=
  Nat.add ec85815_5068_1_226 ec85815_5068_1_213

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_290 :
    Nat :=
  ec85815_5068_1_9 ec85815_5068_1_289

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_291 :
    Nat :=
  Nat.add ec85815_5068_1_229 ec85815_5068_1_215

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_292 :
    Nat :=
  Nat.add ec85815_5068_1_224 ec85815_5068_1_223

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_293 :
    Nat :=
  ec85815_5068_1_7 ec85815_5068_1_291

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_294 :
    Nat :=
  Nat.add ec85815_5068_1_219 ec85815_5068_1_236

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_295 :
    Nat :=
  ec85815_5068_1_9 ec85815_5068_1_294

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_296 :
    Nat :=
  Nat.add ec85815_5068_1_233 ec85815_5068_1_230

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_297 :
    Nat :=
  ec85815_5068_1_7 ec85815_5068_1_296

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_298 :
    Nat :=
  Nat.add ec85815_5068_1_175 ec85815_5068_1_255

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_299 :
    Nat :=
  Nat.add ec85815_5068_1_190 ec85815_5068_1_247

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_300 :
    Nat :=
  ec85815_5068_1_9 ec85815_5068_1_299

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_301 :
    Nat :=
  ec85815_5068_1_9 ec85815_5068_1_298

omit hf hc in
theorem ec85815_5068_1_303 :
    ∀ (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_5068_1_22 (ec85815_5068_1_183 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_132 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_22 ec85815_5068_1_2) :=
  fun (f : Real) ↦ ec85815_5068_1_194 f ec85815_5068_1_2 (ec85815_5068_1_132 f) (ec85815_5068_1_98 f) (ec85815_5068_1_197 f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_304 :
    Nat :=
  Nat.add ec85815_5068_1_179 ec85815_5068_1_276

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_305 :
    Nat :=
  ec85815_5068_1_9 ec85815_5068_1_304

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_306 :
    Nat :=
  Nat.add ec85815_5068_1_198 ec85815_5068_1_283

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_307 :
    Nat :=
  Nat.add ec85815_5068_1_263 ec85815_5068_1_234

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_308 :
    Nat :=
  ec85815_5068_1_9 ec85815_5068_1_306

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_310 :
    Nat :=
  ec85815_5068_1_7 ec85815_5068_1_307

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_311 :
    Nat :=
  Nat.add ec85815_5068_1_248 ec85815_5068_1_257

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_312 :
    Nat :=
  Nat.add ec85815_5068_1_212 ec85815_5068_1_292

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_313 :
    Nat :=
  ec85815_5068_1_9 ec85815_5068_1_312

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_314 :
    Nat :=
  Nat.add ec85815_5068_1_286 ec85815_5068_1_232

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_315 :
    Nat :=
  ec85815_5068_1_9 ec85815_5068_1_314

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_316 :
    Nat :=
  Nat.add ec85815_5068_1_273 ec85815_5068_1_270

omit hf hc in
theorem ec85815_5068_1_317 :
    ∀ (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_5068_1_22 (ec85815_5068_1_183 f)) (ec85815_5068_1_75 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_22 (nat_lit 1)) :=
  fun (f : Real) ↦ ec85815_5068_1_196 f (nat_lit 1) (ec85815_5068_1_75 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec85815_5068_1_302 f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_318 :
    Nat :=
  Nat.add ec85815_5068_1_279 ec85815_5068_1_284

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_319 :
    Nat :=
  Nat.add ec85815_5068_1_290 ec85815_5068_1_268

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_321 :
    Nat :=
  Nat.add ec85815_5068_1_271 ec85815_5068_1_293

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_322 :
    Nat :=
  Nat.add ec85815_5068_1_281 ec85815_5068_1_287

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_323 :
    Nat :=
  Nat.add ec85815_5068_1_267 ec85815_5068_1_301

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_324 :
    Nat :=
  Nat.add ec85815_5068_1_278 ec85815_5068_1_297

omit hf hc in
theorem ec85815_5068_1_325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_5068_1_18 (ec85815_5068_1_243 P f) ec85815_5068_1_8 (ec85815_5068_1_147 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec85815_5068_1_18 (ec85815_5068_1_243 P f) ec85815_5068_1_8 (ec85815_5068_1_181 P f) (ec85815_5068_1_147 P f) (ec85815_5068_1_250 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_328 :
    Nat :=
  Nat.add ec85815_5068_1_310 ec85815_5068_1_295

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_329 :
    Nat :=
  Nat.add ec85815_5068_1_288 ec85815_5068_1_313

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_330 :
    Nat :=
  Nat.add ec85815_5068_1_256 ec85815_5068_1_318

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_332 :
    Nat :=
  Nat.add ec85815_5068_1_308 ec85815_5068_1_305

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_333 :
    Nat :=
  Nat.add ec85815_5068_1_300 ec85815_5068_1_315

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_335 :
    Nat :=
  Nat.add ec85815_5068_1_275 ec85815_5068_1_324

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_337 :
    Nat :=
  Nat.add ec85815_5068_1_311 ec85815_5068_1_316

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_339 :
    Nat :=
  Nat.add ec85815_5068_1_260 ec85815_5068_1_333

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_343 :
    Nat :=
  Nat.add ec85815_5068_1_329 ec85815_5068_1_319

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_344 :
    Nat :=
  Nat.add ec85815_5068_1_328 ec85815_5068_1_321

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_346 :
    Nat :=
  Nat.add ec85815_5068_1_323 ec85815_5068_1_332

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_348 :
    Nat :=
  Nat.add ec85815_5068_1_322 ec85815_5068_1_337

omit hf hc in
theorem ec85815_5068_1_350 :
    ∀ (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_195 f) (Nat.add ec85815_5068_1_46 ec85815_5068_1_60) Bool.false :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_5068_1_195 f) (ec85815_5068_1_75 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_5068_1_132 f)) ec85815_5068_1_46 ec85815_5068_1_60 (ec85815_5068_1_194 f (nat_lit 1) (ec85815_5068_1_75 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec85815_5068_1_302 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_5068_1_195 f) (ec85815_5068_1_132 f) ec85815_5068_1_50 (nat_lit 2) (ec85815_5068_1_196 f ec85815_5068_1_2 (ec85815_5068_1_132 f) (ec85815_5068_1_98 f) (ec85815_5068_1_197 f))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_5068_1_132 f) (ec85815_5068_1_75 f) Bool.false (nat_lit 1) (nat_lit 1) (ec85815_5068_1_177 f))

omit hf hc in
theorem ec85815_5068_1_355 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5068_1_106 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec85815_5068_1_29 ec85815_5068_1_127 (Nat.add ec85815_5068_1_68 ec85815_5068_1_81) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5068_1_106 (nat_lit 0) (ec85815_5068_1_31 ec85815_5068_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec85815_5068_1_138) (ec85815_5068_1_136 ec85815_5068_1_6 ec85815_5068_1_106 ec85815_5068_1_63 ec85815_5068_1_135) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_5068_1_138 ec85815_5068_1_68 ec85815_5068_1_81 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_5068_1_138 ec85815_5068_1_49 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_5068_1_138 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5068_1_38 (nat_lit 0) ec85815_5068_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec85815_5068_1_138) (ec85815_5068_1_139 (nat_lit 1) ec85815_5068_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec85815_5068_1_246) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec85815_5068_1_138 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec85815_5068_1_38) ec85815_5068_1_106 ec85815_5068_1_52 ec85815_5068_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_5068_1_138 ec85815_5068_1_38 ec85815_5068_1_43 (nat_lit 1000000) (ec85815_5068_1_136 (nat_lit 1) ec85815_5068_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec85815_5068_1_246)) (ec85815_5068_1_139 ec85815_5068_1_6 ec85815_5068_1_106 ec85815_5068_1_63 ec85815_5068_1_135) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec85815_5068_1_106 ec85815_5068_1_38 Bool.false (nat_lit 1000000) (nat_lit 0) ec85815_5068_1_96)))

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_357 :
    Nat :=
  Nat.add ec85815_5068_1_330 ec85815_5068_1_343

omit hf hc in
theorem ec85815_5068_1_358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5068_1_24 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5068_1_106 (ec85815_5068_1_24 P) ec85815_5068_1_355 (ec85815_5068_1_110 P)

omit hf hc in
theorem ec85815_5068_1_359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_5068_1_24 P) ec85815_5068_1_25) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_5068_1_73 P).1 (ec85815_5068_1_358 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_361 :
    Nat :=
  Nat.add ec85815_5068_1_335 ec85815_5068_1_344

omit hf hc in
theorem ec85815_5068_1_363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)

omit hf hc in
theorem ec85815_5068_1_364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)

omit hf hc in
theorem ec85815_5068_1_365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_150 (ec85815_5068_1_362 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)

omit hf hc in
theorem ec85815_5068_1_367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)

omit hf hc in
theorem ec85815_5068_1_368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_5068_1_366 P f)

omit hf hc in
theorem ec85815_5068_1_369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_5068_1_366 P f)

omit hf hc in
theorem ec85815_5068_1_370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_5068_1_366 P f)

omit hf hc in
theorem ec85815_5068_1_371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_5068_1_366 P f)

omit hf hc in
theorem ec85815_5068_1_373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_5068_1_366 P f)

omit hf hc in
theorem ec85815_5068_1_374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_5068_1_366 P f)

omit hf hc in
theorem ec85815_5068_1_375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_5068_1_366 P f)

omit hf hc in
theorem ec85815_5068_1_377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_5068_1_366 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_379 :
    Nat :=
  Nat.add ec85815_5068_1_339 ec85815_5068_1_346

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_380 :
    Nat :=
  Nat.add ec85815_5068_1_348 ec85815_5068_1_357

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_381 :
    Nat :=
  Nat.add ec85815_5068_1_361 ec85815_5068_1_379

omit hf hc in
theorem ec85815_5068_1_382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_148 (ec85815_5068_1_360 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_148 ec85815_5068_1_16 (ec85815_5068_1_360 P f) (ec85815_5068_1_365 P f)

omit hf hc in
theorem ec85815_5068_1_383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_146 (ec85815_5068_1_356 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_146 ec85815_5068_1_12 (ec85815_5068_1_356 P f) (ec85815_5068_1_382 P f)

omit hf hc in
theorem ec85815_5068_1_384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_144 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 ec85815_5068_1_141) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_364 P f ec85815_5068_1_141 (ec85815_5068_1_144 f) (ec85815_5068_1_354 P f) (ec85815_5068_1_383 P f)

omit hf hc in
theorem ec85815_5068_1_385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_141 (ec85815_5068_1_354 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_141 (ec85815_5068_1_144 f) (ec85815_5068_1_354 P f) (ec85815_5068_1_383 P f)

omit hf hc in
theorem ec85815_5068_1_387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (ec85815_5068_1_240 P f) ec85815_5068_1_176 → @LT.lt.{0} Real Real.instLT (ec85815_5068_1_144 f) (ec85815_5068_1_240 P f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_231 ec85815_5068_1_176) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_369 P f (ec85815_5068_1_144 f) (ec85815_5068_1_240 P f) ec85815_5068_1_231 ec85815_5068_1_176 (ec85815_5068_1_384 P f)

omit hf hc in
theorem ec85815_5068_1_389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_133 (ec85815_5068_1_353 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_133 ec85815_5068_1_109 (ec85815_5068_1_353 P f) (ec85815_5068_1_385 P f)

omit hf hc in
theorem ec85815_5068_1_394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_129 (ec85815_5068_1_352 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_129 (ec85815_5068_1_95 P) (ec85815_5068_1_352 P f) (ec85815_5068_1_389 P f)

omit hf hc in
theorem ec85815_5068_1_397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_128 (ec85815_5068_1_351 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_128 ec85815_5068_1_17 (ec85815_5068_1_351 P f) (ec85815_5068_1_394 P f)

omit hf hc in
theorem ec85815_5068_1_404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_126 (ec85815_5068_1_349 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_126 ec85815_5068_1_13 (ec85815_5068_1_349 P f) (ec85815_5068_1_397 P f)

omit hf hc in
theorem ec85815_5068_1_413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_40 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 ec85815_5068_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_364 P f ec85815_5068_1_124 (ec85815_5068_1_40 P) (ec85815_5068_1_347 P f) (ec85815_5068_1_404 P f)

omit hf hc in
theorem ec85815_5068_1_414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_124 (ec85815_5068_1_347 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_124 (ec85815_5068_1_40 P) (ec85815_5068_1_347 P f) (ec85815_5068_1_404 P f)

omit hf hc in
theorem ec85815_5068_1_420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (ec85815_5068_1_19 P) ec85815_5068_1_167 → @LE.le.{0} Real Real.instLE (ec85815_5068_1_40 P) (ec85815_5068_1_19 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_216 ec85815_5068_1_167) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_374 P f (ec85815_5068_1_40 P) (ec85815_5068_1_19 P) ec85815_5068_1_216 ec85815_5068_1_167 (ec85815_5068_1_413 P f)

omit hf hc in
theorem ec85815_5068_1_423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_121 (ec85815_5068_1_345 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_121 (ec85815_5068_1_105 P) (ec85815_5068_1_345 P f) (ec85815_5068_1_414 P f)

omit hf hc in
theorem ec85815_5068_1_425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) ec85815_5068_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150 ec85815_5068_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_367 P f ec85815_5068_1_118 ec85815_5068_1_15 (ec85815_5068_1_342 P f) (ec85815_5068_1_423 P f)

omit hf hc in
theorem ec85815_5068_1_427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_118 (ec85815_5068_1_342 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_118 ec85815_5068_1_15 (ec85815_5068_1_342 P f) (ec85815_5068_1_423 P f)

omit hf hc in
theorem ec85815_5068_1_433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_115 (ec85815_5068_1_341 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_115 (ec85815_5068_1_101 P) (ec85815_5068_1_341 P f) (ec85815_5068_1_427 P f)

omit hf hc in
theorem ec85815_5068_1_434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (ec85815_5068_1_101 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150 ec85815_5068_1_115) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_367 P f ec85815_5068_1_115 (ec85815_5068_1_101 P) (ec85815_5068_1_341 P f) (ec85815_5068_1_427 P f)

omit hf hc in
theorem ec85815_5068_1_435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) ec85815_5068_1_15 ec85815_5068_1_211 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_101 P) ec85815_5068_1_15) (Nat.add ec85815_5068_1_210 ec85815_5068_1_211) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_373 P f (ec85815_5068_1_101 P) ec85815_5068_1_15 ec85815_5068_1_210 ec85815_5068_1_211 (ec85815_5068_1_434 P f)

omit hf hc in
theorem ec85815_5068_1_439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_113 (ec85815_5068_1_340 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_113 (ec85815_5068_1_122 P) (ec85815_5068_1_340 P f) (ec85815_5068_1_433 P f)

omit hf hc in
theorem ec85815_5068_1_440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_111 (ec85815_5068_1_338 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_111 (ec85815_5068_1_85 f) (ec85815_5068_1_338 P f) (ec85815_5068_1_439 P f)

omit hf hc in
theorem ec85815_5068_1_442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (ec85815_5068_1_85 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150 ec85815_5068_1_111) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_367 P f ec85815_5068_1_111 (ec85815_5068_1_85 f) (ec85815_5068_1_338 P f) (ec85815_5068_1_439 P f)

omit hf hc in
theorem ec85815_5068_1_444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_145 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 ec85815_5068_1_108) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_364 P f ec85815_5068_1_108 (ec85815_5068_1_145 P) (ec85815_5068_1_336 P f) (ec85815_5068_1_440 P f)

omit hf hc in
theorem ec85815_5068_1_445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (ec85815_5068_1_145 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150 ec85815_5068_1_108) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_367 P f ec85815_5068_1_108 (ec85815_5068_1_145 P) (ec85815_5068_1_336 P f) (ec85815_5068_1_440 P f)

omit hf hc in
theorem ec85815_5068_1_446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_108 (ec85815_5068_1_336 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_108 (ec85815_5068_1_145 P) (ec85815_5068_1_336 P f) (ec85815_5068_1_440 P f)

omit hf hc in
theorem ec85815_5068_1_448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (ec85815_5068_1_85 f) ec85815_5068_1_205 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_145 P) (ec85815_5068_1_85 f)) (Nat.add ec85815_5068_1_201 ec85815_5068_1_205) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_373 P f (ec85815_5068_1_145 P) (ec85815_5068_1_85 f) ec85815_5068_1_201 ec85815_5068_1_205 (ec85815_5068_1_445 P f)

omit hf hc in
theorem ec85815_5068_1_449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_101 P) ec85815_5068_1_15) ec85815_5068_1_283 → @Eq.{1} Real (ec85815_5068_1_145 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_101 P) ec85815_5068_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_198 ec85815_5068_1_283) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_375 P f (ec85815_5068_1_145 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_101 P) ec85815_5068_1_15) ec85815_5068_1_198 ec85815_5068_1_283 (ec85815_5068_1_444 P f)

omit hf hc in
theorem ec85815_5068_1_450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_5 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 ec85815_5068_1_103) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_364 P f ec85815_5068_1_103 (ec85815_5068_1_5 f) (ec85815_5068_1_334 P f) (ec85815_5068_1_446 P f)

omit hf hc in
theorem ec85815_5068_1_451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_103 (ec85815_5068_1_334 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_103 (ec85815_5068_1_5 f) (ec85815_5068_1_334 P f) (ec85815_5068_1_446 P f)

omit hf hc in
theorem ec85815_5068_1_460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_99 (ec85815_5068_1_331 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_99 (ec85815_5068_1_87 f) (ec85815_5068_1_331 P f) (ec85815_5068_1_451 P f)

omit hf hc in
theorem ec85815_5068_1_464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_89 (ec85815_5068_1_327 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_89 (ec85815_5068_1_92 P) (ec85815_5068_1_327 P f) (ec85815_5068_1_460 P f)

omit hf hc in
theorem ec85815_5068_1_472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_80 (ec85815_5068_1_326 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_80 (ec85815_5068_1_86 P) (ec85815_5068_1_326 P f) (ec85815_5068_1_464 P f)

omit hf hc in
theorem ec85815_5068_1_476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_74 (ec85815_5068_1_320 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_74 (ec85815_5068_1_125 P) (ec85815_5068_1_320 P f) (ec85815_5068_1_472 P f)

omit hf hc in
theorem ec85815_5068_1_478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (ec85815_5068_1_125 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150 ec85815_5068_1_74) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_367 P f ec85815_5068_1_74 (ec85815_5068_1_125 P) (ec85815_5068_1_320 P f) (ec85815_5068_1_472 P f)

omit hf hc in
theorem ec85815_5068_1_482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_185 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 ec85815_5068_1_72) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_364 P f ec85815_5068_1_72 (ec85815_5068_1_185 P f) (ec85815_5068_1_309 P f) (ec85815_5068_1_476 P f)

omit hf hc in
theorem ec85815_5068_1_483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (ec85815_5068_1_185 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150 ec85815_5068_1_72) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_367 P f ec85815_5068_1_72 (ec85815_5068_1_185 P f) (ec85815_5068_1_309 P f) (ec85815_5068_1_476 P f)

omit hf hc in
theorem ec85815_5068_1_484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_72 (ec85815_5068_1_309 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_72 (ec85815_5068_1_185 P f) (ec85815_5068_1_309 P f) (ec85815_5068_1_476 P f)

omit hf hc in
theorem ec85815_5068_1_486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (ec85815_5068_1_125 P) ec85815_5068_1_180 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_185 P f) (ec85815_5068_1_125 P)) (Nat.add ec85815_5068_1_178 ec85815_5068_1_180) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_373 P f (ec85815_5068_1_185 P f) (ec85815_5068_1_125 P) ec85815_5068_1_178 ec85815_5068_1_180 (ec85815_5068_1_483 P f)

omit hf hc in
theorem ec85815_5068_1_487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_69 (ec85815_5068_1_245 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_69 (ec85815_5068_1_240 P f) (ec85815_5068_1_245 P) (ec85815_5068_1_484 P f)

omit hf hc in
theorem ec85815_5068_1_488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (ec85815_5068_1_240 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150 ec85815_5068_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_367 P f ec85815_5068_1_69 (ec85815_5068_1_240 P f) (ec85815_5068_1_245 P) (ec85815_5068_1_484 P f)

omit hf hc in
theorem ec85815_5068_1_489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5068_1_240 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 ec85815_5068_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_364 P f ec85815_5068_1_69 (ec85815_5068_1_240 P f) (ec85815_5068_1_245 P) (ec85815_5068_1_484 P f)

omit hf hc in
theorem ec85815_5068_1_490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_145 P) (ec85815_5068_1_85 f)) ec85815_5068_1_276 → @Eq.{1} Real (ec85815_5068_1_185 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_145 P) (ec85815_5068_1_85 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_179 ec85815_5068_1_276) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_375 P f (ec85815_5068_1_185 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_145 P) (ec85815_5068_1_85 f)) ec85815_5068_1_179 ec85815_5068_1_276 (ec85815_5068_1_482 P f)

omit hf hc in
theorem ec85815_5068_1_491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_61 (ec85815_5068_1_220 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_61 (ec85815_5068_1_97 P) (ec85815_5068_1_220 P) (ec85815_5068_1_487 P f)

omit hf hc in
theorem ec85815_5068_1_494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_185 P f) (ec85815_5068_1_125 P)) ec85815_5068_1_255 → @Eq.{1} Real (ec85815_5068_1_240 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_185 P f) (ec85815_5068_1_125 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_175 ec85815_5068_1_255) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_375 P f (ec85815_5068_1_240 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_185 P f) (ec85815_5068_1_125 P)) ec85815_5068_1_175 ec85815_5068_1_255 (ec85815_5068_1_489 P f)

omit hf hc in
theorem ec85815_5068_1_497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_55 (ec85815_5068_1_164 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_55 (ec85815_5068_1_107 P) (ec85815_5068_1_164 P) (ec85815_5068_1_491 P f)

omit hf hc in
theorem ec85815_5068_1_500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (ec85815_5068_1_19 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150 ec85815_5068_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_367 P f ec85815_5068_1_42 (ec85815_5068_1_19 P) ec85815_5068_1_137 (ec85815_5068_1_497 P f)

omit hf hc in
theorem ec85815_5068_1_501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_42 ec85815_5068_1_137 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_42 (ec85815_5068_1_19 P) ec85815_5068_1_137 (ec85815_5068_1_497 P f)

omit hf hc in
theorem ec85815_5068_1_506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) ec85815_5068_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150 ec85815_5068_1_26) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_367 P f ec85815_5068_1_26 ec85815_5068_1_90 ec85815_5068_1_88 (ec85815_5068_1_501 P f)

omit hf hc in
theorem ec85815_5068_1_507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_26 ec85815_5068_1_88 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_26 ec85815_5068_1_90 ec85815_5068_1_88 (ec85815_5068_1_501 P f)

omit hf hc in
theorem ec85815_5068_1_511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f) ec85815_5068_1_3 ec85815_5068_1_62 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_363 P f ec85815_5068_1_3 ec85815_5068_1_14 ec85815_5068_1_62 (ec85815_5068_1_507 P f)

omit hf hc in
theorem ec85815_5068_1_515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_5068_1_90) (Nat.mul (nat_lit 100) ec85815_5068_1_161) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_368 P f ec85815_5068_1_90 ec85815_5068_1_161 (nat_lit 100) (ec85815_5068_1_506 P f)

omit hf hc in
theorem ec85815_5068_1_521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5068_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_150 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_364 P f (nat_lit 1) ec85815_5068_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 39106433844172)) (ec85815_5068_1_511 P f)

omit hf hc in
theorem ec85815_5068_1_522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)) ec85815_5068_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_150 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_367 P f (nat_lit 1) ec85815_5068_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 39106433844172)) (ec85815_5068_1_511 P f)

omit hf hc in
theorem ec85815_5068_1_523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_101 P) ec85815_5068_1_15) (Nat.add ec85815_5068_1_210 ec85815_5068_1_211) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_435 P f (ec85815_5068_1_425 P f)

omit hf hc in
theorem ec85815_5068_1_528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_5068_1_38)) (Nat.mul (nat_lit 69) ec85815_5068_1_154) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_371 P f ec85815_5068_1_38 ec85815_5068_1_154 (nat_lit 69) (ec85815_5068_1_521 P f)

omit hf hc in
theorem ec85815_5068_1_531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LT.lt.{0} Real Real.instLT (ec85815_5068_1_144 f) (ec85815_5068_1_240 P f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_231 ec85815_5068_1_176) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_387 P f (ec85815_5068_1_488 P f)

omit hf hc in
theorem ec85815_5068_1_532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5068_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add (nat_lit 0) ec85815_5068_1_153) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_369 P f OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5068_1_38 (nat_lit 0) ec85815_5068_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_5068_1_366 P f)) (ec85815_5068_1_522 P f)

omit hf hc in
theorem ec85815_5068_1_533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add (nat_lit 0) ec85815_5068_1_153) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_532 P f OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hf hc in
theorem ec85815_5068_1_534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_5068_1_90) ec85815_5068_1_166 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_5068_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_5068_1_90) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_158 ec85815_5068_1_166) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_369 P f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_5068_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_5068_1_90) ec85815_5068_1_158 ec85815_5068_1_166 (ec85815_5068_1_528 P f)

omit hf hc in
theorem ec85815_5068_1_535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 2638720045542)) ec85815_5068_1_159) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_377 P f ec85815_5068_1_159 Bool.true (nat_lit 2638720045542) (ec85815_5068_1_533 P f)

omit hf hc in
theorem ec85815_5068_1_536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) ec85815_5068_1_242 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_163 ec85815_5068_1_242) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_370 P f ec85815_5068_1_163 ec85815_5068_1_242 Bool.true Bool.true (ec85815_5068_1_535 P f)

omit hf hc in
theorem ec85815_5068_1_539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_145 P) (ec85815_5068_1_85 f)) (Nat.add ec85815_5068_1_201 ec85815_5068_1_205) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_448 P f (ec85815_5068_1_442 P f)

omit hf hc in
theorem ec85815_5068_1_554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LE.le.{0} Real Real.instLE (ec85815_5068_1_40 P) (ec85815_5068_1_19 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_216 ec85815_5068_1_167) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_420 P f (ec85815_5068_1_500 P f)

omit hf hc in
theorem ec85815_5068_1_560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_216 ec85815_5068_1_167) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_554 P f (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_5068_1_24 P) (ec85815_5068_1_4 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1 (ec85815_5068_1_358 P))

omit hf hc in
theorem ec85815_5068_1_564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 192937894399)) ec85815_5068_1_264) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_377 P f ec85815_5068_1_264 Bool.false (nat_lit 192937894399) (ec85815_5068_1_560 P f)

omit hf hc in
theorem ec85815_5068_1_571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) ec85815_5068_1_301 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_267 ec85815_5068_1_301) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_370 P f ec85815_5068_1_267 ec85815_5068_1_301 Bool.false Bool.false (ec85815_5068_1_564 P f)

omit hf hc in
theorem ec85815_5068_1_580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_185 P f) (ec85815_5068_1_125 P)) (Nat.add ec85815_5068_1_178 ec85815_5068_1_180) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_486 P f (ec85815_5068_1_478 P f)

omit hf hc in
theorem ec85815_5068_1_582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_5068_1_145 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_101 P) ec85815_5068_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_198 ec85815_5068_1_283) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_449 P f (ec85815_5068_1_523 P f)

omit hf hc in
theorem ec85815_5068_1_585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_198 ec85815_5068_1_283) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_582 P f ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec85815_5068_1_140 P) (ec85815_5068_1_91 P) Bool.false (nat_lit 10) (nat_lit 1) (ec85815_5068_1_134 P) (@Eq.refl.{1} Bool Bool.true)).1 (ec85815_5068_1_359 P))

omit hf hc in
theorem ec85815_5068_1_590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_5068_1_306) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_377 P f ec85815_5068_1_306 Bool.false (nat_lit 12799) (ec85815_5068_1_585 P f)

omit hf hc in
theorem ec85815_5068_1_592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) ec85815_5068_1_305 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_308 ec85815_5068_1_305) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_370 P f ec85815_5068_1_308 ec85815_5068_1_305 Bool.false Bool.false (ec85815_5068_1_590 P f)

omit hf hc in
theorem ec85815_5068_1_599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_5068_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_5068_1_90) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_158 ec85815_5068_1_166) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_534 P f (ec85815_5068_1_515 P f)

omit hf hc in
theorem ec85815_5068_1_600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_158 ec85815_5068_1_166) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_599 P f OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit hf hc in
theorem ec85815_5068_1_601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.mul (Nat.succ (nat_lit 38436837946)) ec85815_5068_1_241) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_377 P f ec85815_5068_1_241 Bool.true (nat_lit 38436837946) (ec85815_5068_1_600 P f)

omit hf hc in
theorem ec85815_5068_1_602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_5068_1_185 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_145 P) (ec85815_5068_1_85 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_179 ec85815_5068_1_276) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_490 P f (ec85815_5068_1_539 P f)

omit hf hc in
theorem ec85815_5068_1_612 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @Eq.{1} Real (ec85815_5068_1_240 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5068_1_185 P f) (ec85815_5068_1_125 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_175 ec85815_5068_1_255) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_494 P f (ec85815_5068_1_580 P f)

omit hf hc in
theorem ec85815_5068_1_620 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add ec85815_5068_1_163 ec85815_5068_1_242) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_536 P f (ec85815_5068_1_601 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_121

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_157 :
    Nat :=
  ec85815_5526_1_143 (nat_lit 1)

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
theorem ec27420_3653_1_324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) ec27420_3653_1_71 ec27420_3653_1_158 → @Eq.{1} Real ec27420_3653_1_71 ec27420_3653_1_8 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_100 ec27420_3653_1_158) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_244 P ec27420_3653_1_8 ec27420_3653_1_71 ec27420_3653_1_100 ec27420_3653_1_158 (ec27420_3653_1_316 P)

omit hy in
theorem ec27420_3653_1_327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec27420_3653_1_25) (Nat.mul (nat_lit 1048576) ec27420_3653_1_98) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_242 P ec27420_3653_1_25 ec27420_3653_1_98 (nat_lit 1048576) (ec27420_3653_1_323 P)

omit hy in
theorem ec27420_3653_1_335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) (ec27420_3653_1_106 P) ec27420_3653_1_142 → @Eq.{1} Real (ec27420_3653_1_106 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27420_3653_1_86 P) (ec27420_3653_1_13 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_184 ec27420_3653_1_142) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_244 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27420_3653_1_86 P) (ec27420_3653_1_13 P)) (ec27420_3653_1_106 P) ec27420_3653_1_184 ec27420_3653_1_142 (ec27420_3653_1_331 P)

omit hy in
theorem ec27420_3653_1_339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec27420_3653_1_71 ec27420_3653_1_8 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_100 ec27420_3653_1_158) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_324 P (ec27420_3653_1_231 P ec27420_3653_1_87 ec27420_3653_1_71 (ec27420_3653_1_225 P) (ec27420_3653_1_248 P))

omit hy in
theorem ec27420_3653_1_340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_100 ec27420_3653_1_158) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_339 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec27420_3653_1_69 Bool.false (nat_lit 1000000) (nat_lit 1) ec27420_3653_1_67)

omit hy in
theorem ec27420_3653_1_356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec27420_3653_1_106 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27420_3653_1_86 P) (ec27420_3653_1_13 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_184 ec27420_3653_1_142) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_335 P (ec27420_3653_1_263 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


