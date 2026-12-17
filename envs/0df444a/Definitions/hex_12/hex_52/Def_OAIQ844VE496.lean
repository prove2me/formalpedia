-- Prove2me | Definitions.hex_12.hex_52.Def_OAIQ844VE496
-- name    : OAIQ844VE496
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T03:05:14.365627+00:00
-- url     : https://prove2.me/theorems/125262ff-42c5-5f93-873c-cc5e96069f68
-- title:
--   Definitions bundle OAIQ844VE496 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 227 declarations of OpenAI's Lean: 225 definitions and 2 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_161`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_192`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_198`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_200`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_146`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_251`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_309`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_320`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_326`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_327`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_331`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_334`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_336`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_338`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_340`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_341`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_342`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_345`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_347`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_349`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_351`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_352` and 185 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE490`, `OAIQ844VE493` and `OAIQ844VE494` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE502`, `OAIQ844VE503`, `OAIQ844VE504`, `OAIQ844VE505` and `OAIQ844VE506`.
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
import Definitions.hex_98.hex_85.Def_OAIQ844VE493
import Definitions.hex_37.hex_b1.Def_OAIQ844VE494

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec85815_5068_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_61

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_69

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_72

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_74

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_80

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_89

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_99

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_103

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_108

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_111

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_113

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_115

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_118

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_121

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_124

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_126

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_128

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_129

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_133

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_141

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_146

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_148

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_251 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec85815_5068_1_18 (ec85815_5068_1_243 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_309 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_69 (ec85815_5068_1_240 P f) (ec85815_5068_1_245 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_320 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_72) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_72 (ec85815_5068_1_185 P f) (ec85815_5068_1_309 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_326 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_74) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_74 (ec85815_5068_1_125 P) (ec85815_5068_1_320 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_327 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_80 (ec85815_5068_1_86 P) (ec85815_5068_1_326 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_331 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_89) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_89 (ec85815_5068_1_92 P) (ec85815_5068_1_327 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_334 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_99 (ec85815_5068_1_87 f) (ec85815_5068_1_331 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_336 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_103) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_103 (ec85815_5068_1_5 f) (ec85815_5068_1_334 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_338 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_108) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_108 (ec85815_5068_1_145 P) (ec85815_5068_1_336 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_340 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_111) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_111 (ec85815_5068_1_85 f) (ec85815_5068_1_338 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_341 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_113) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_113 (ec85815_5068_1_122 P) (ec85815_5068_1_340 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_342 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_115) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_115 (ec85815_5068_1_101 P) (ec85815_5068_1_341 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_345 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_118 ec85815_5068_1_15 (ec85815_5068_1_342 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_347 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_121) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_121 (ec85815_5068_1_105 P) (ec85815_5068_1_345 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_349 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_124) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_124 (ec85815_5068_1_40 P) (ec85815_5068_1_347 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_351 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_126) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_126 ec85815_5068_1_13 (ec85815_5068_1_349 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_352 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_128) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_128 ec85815_5068_1_17 (ec85815_5068_1_351 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_353 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_129) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_129 (ec85815_5068_1_95 P) (ec85815_5068_1_352 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_354 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_133) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_133 ec85815_5068_1_109 (ec85815_5068_1_353 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_356 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_141) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_141 (ec85815_5068_1_144 f) (ec85815_5068_1_354 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_360 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_146) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_146 ec85815_5068_1_12 (ec85815_5068_1_356 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_362 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39106433844172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39106433844172) ec85815_5068_1_148) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39106433844172) ec85815_5068_1_148 ec85815_5068_1_16 (ec85815_5068_1_360 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_366 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 39106433844172) ec85815_5068_1_150 (ec85815_5068_1_362 P f)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_637 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_5068_1_239 P f

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_0 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_5 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_10 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_16 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 400) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec85815_5235_1_3

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_4

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_22 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5235_1_1 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_24 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5235_1_0 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_28 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_1 (ec85815_5235_1_5 P i)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_19

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_34 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5235_1_22 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_38 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5235_1_28 P i)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_32

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_43 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec85815_5235_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_44 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) (nat_lit 1) ec85815_5235_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2507115855767621640))

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_40

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_45

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_47

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_48

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_49

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_55 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_5235_1_0 P) ec85815_5235_1_23

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_54

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_59 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5235_1_55 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_57

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_61

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_63

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_68 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5235_1_33 ec85815_5235_1_53 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_69 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5235_1_33 ec85815_5235_1_52 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_66

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_72 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_5235_1_69 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_73 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_5235_1_68 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_70

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_76 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5235_1_73 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_77 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5235_1_72 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_78 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5235_1_33 ec85815_5235_1_60 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_80 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_5235_1_78 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_75

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_82 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5235_1_80 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_81

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_83

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_85

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_86

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_88 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5235_1_33 (ec85815_5235_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_89 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec85815_5235_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec85815_5235_1_3 ec85815_5235_1_64 ec85815_5235_1_43

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_90 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5235_1_88 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_87

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_92 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) ec85815_5235_1_4 ec85815_5235_1_65 ec85815_5235_1_44

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_91

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_93

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_99 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_5235_1_18 ec85815_5235_1_89

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_114 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_19) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) ec85815_5235_1_19 (ec85815_5235_1_34 P) ec85815_5235_1_92

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_157 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_32) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) ec85815_5235_1_32 ec85815_5235_1_56 (ec85815_5235_1_114 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_164 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_40) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) ec85815_5235_1_40 (ec85815_5235_1_25 m) (ec85815_5235_1_157 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_183 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_45) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) ec85815_5235_1_45 (ec85815_5235_1_55 P) (ec85815_5235_1_164 P m)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_193 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) ec85815_5235_1_47 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5235_1_183 P m)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_204 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_48) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) ec85815_5235_1_48 ec85815_5235_1_17 (ec85815_5235_1_193 P m)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_213 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_49) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) ec85815_5235_1_49 (ec85815_5235_1_88 P) (ec85815_5235_1_204 P m)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_217 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Nat → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_54) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) ec85815_5235_1_54 (ec85815_5235_1_38 P i) (ec85815_5235_1_213 P m)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_219 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Nat → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_57) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) ec85815_5235_1_57 ec85815_5235_1_14 (ec85815_5235_1_217 P m i)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_222 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Nat → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_61) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) ec85815_5235_1_61 ec85815_5235_1_15 (ec85815_5235_1_219 P m i)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_226 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Nat → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_63) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) ec85815_5235_1_63 (ec85815_5235_1_59 P) (ec85815_5235_1_222 P m i)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_227 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Nat → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_66) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) ec85815_5235_1_66 (ec85815_5235_1_24 P) (ec85815_5235_1_226 P m i)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_232 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Nat → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_70) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) ec85815_5235_1_70 (ec85815_5235_1_77 P) (ec85815_5235_1_227 P m i)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_236 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Nat → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_75) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) ec85815_5235_1_75 ec85815_5235_1_11 (ec85815_5235_1_232 P m i)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_237 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Nat → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_81) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) ec85815_5235_1_81 (ec85815_5235_1_69 P) (ec85815_5235_1_236 P m i)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_239 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Nat → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_83) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) ec85815_5235_1_83 (ec85815_5235_1_90 P) (ec85815_5235_1_237 P m i)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_240 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Nat → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_85) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) ec85815_5235_1_85 (ec85815_5235_1_82 P) (ec85815_5235_1_239 P m i)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_242 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Nat → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_86) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) ec85815_5235_1_86 (ec85815_5235_1_10 P) (ec85815_5235_1_240 P m i)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_243 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Nat → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_87) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) ec85815_5235_1_87 (ec85815_5235_1_76 P) (ec85815_5235_1_242 P m i)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_245 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Nat → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_91) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) ec85815_5235_1_91 (ec85815_5235_1_68 P) (ec85815_5235_1_243 P m i)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_246 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Nat → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) ec85815_5235_1_93) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) ec85815_5235_1_93 (ec85815_5235_1_78 P) (ec85815_5235_1_245 P m i)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_252 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Nat → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_468 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_5 P i

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_469 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_28 P i

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_3 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_9 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7428) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_38 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_57 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_61 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 220) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_64 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 350) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_68 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_72 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_74 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 360) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_75 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.rate P C i

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_78 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_88 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prec P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.T P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_91 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_64 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec85815_5526_1_48

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_97 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_20 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_103 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_38 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec85815_5526_1_45

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_108 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_14 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_118 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_74 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_119 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec85815_5526_1_48 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec85815_5526_1_48) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec85815_5526_1_48

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec85815_5526_1_7

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_123 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec85815_5526_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec85815_5526_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) ec85815_5526_1_45

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_127 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_75 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_145 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_5526_1_20 (ec85815_5526_1_3 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_148 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_20 (ec85815_5526_1_57 P i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_149 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec85815_5526_1_72 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_152 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_97 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec85815_5526_1_104

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec85815_5526_1_93

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_166 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_5526_1_103 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_167 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_108 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_169 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ Real.log (ec85815_5526_1_148 P i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_175 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec85815_5526_1_103 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_179 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec85815_5526_1_93 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec85815_5526_1_93) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec85815_5526_1_93

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_189 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_145 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_192 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_5526_1_20 (ec85815_5526_1_88 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_221 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_148 P i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_236 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) (nat_lit 1) ec85815_5526_1_71 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2517561785331727992))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_241 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec85815_5526_1_167 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_248 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) (nat_lit 1) ec85815_5526_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_268 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec85815_5526_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_5526_1_160

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_270 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec85815_5526_1_154 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec85815_5526_1_154

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_276 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec85815_5526_1_152 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_281 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) (nat_lit 1) ec85815_5526_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_290 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_192 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_291 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_221 P i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_292 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (ec85815_5526_1_108 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_295 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) (ec85815_5526_1_108 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_303 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7428) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7428) (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7428))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_305 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076416004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076416004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076416004) (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076416004))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_313 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 540911616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 540911616) (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 540911616))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_316 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_317 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233322683185623430736093904924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233322683185623430736093904924) (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 233322683185623430736093904924))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_322 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 459069005434532))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_323 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_324 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2520173762854780928))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_328 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_331 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 231127295876))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_334 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 553406695424) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 553406695424) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 553406695424) (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 553406695424))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_339 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_340 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_342 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec85815_5526_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) ec85815_5526_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) ec85815_5526_1_104 (ec85815_5526_1_72 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_346 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85774360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 85774360) (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 85774360))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_348 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_356 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_357 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_362 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) (nat_lit 1) (ec85815_5526_1_127 P C i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2383319334323274069017800))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_372 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_167 P) ec85815_5526_1_79

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_457 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_379 (ec85815_5526_1_38 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_475 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec85815_5526_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec85815_5526_1_7 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5526_1_292 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_505 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_5526_1_378 (ec85815_5526_1_3 P C) ec85815_5526_1_81

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_507 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_1 ec85815_5526_1_65 ec85815_5526_1_322

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_508 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec85815_5526_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec85815_5526_1_23 ec85815_5526_1_134 ec85815_5526_1_248

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_510 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec85815_5526_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec85815_5526_1_22 ec85815_5526_1_66 ec85815_5526_1_356

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_511 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_457 P ec85815_5526_1_94

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_513 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec85815_5526_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec85815_5526_1_44 ec85815_5526_1_134 ec85815_5526_1_281

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_514 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7428) ec85815_5526_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7428) ec85815_5526_1_32 ec85815_5526_1_66 ec85815_5526_1_303

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_516 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec85815_5526_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) ec85815_5526_1_39 ec85815_5526_1_66 ec85815_5526_1_323

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_517 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) ec85815_5526_1_6 ec85815_5526_1_134 ec85815_5526_1_236

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_522 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P ec85815_5526_1_492

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_528 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_174 (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_529 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_511 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_531 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_13) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) ec85815_5526_1_13 ec85815_5526_1_134 (ec85815_5526_1_362 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_537 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_5526_1_20 (ec85815_5526_1_505 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_539 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec85815_5526_1_48) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_119 (ec85815_5526_1_152 P) ec85815_5526_1_357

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
@[reducible] noncomputable def ec27420_3653_1_124 :
    Nat :=
  ec27420_3653_1_93 ec27420_3653_1_39

omit hy in
@[reducible] noncomputable def ec27420_3653_1_139 :
    Nat :=
  ec27420_3653_1_93 ec27420_3653_1_52

omit hy in
@[reducible] noncomputable def ec27420_3653_1_161 :
    Nat :=
  ec27420_3653_1_93 ec27420_3653_1_91

omit hy in
theorem ec27420_3653_1_189 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec27420_3653_1_21 ec27420_3653_1_95 ec27420_3653_1_2 ec27420_3653_1_40 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec27420_3653_1_21 ec27420_3653_1_95 ec27420_3653_1_2 ec27420_3653_1_69 ec27420_3653_1_40 ec27420_3653_1_116

omit hy in
@[reducible] noncomputable def ec27420_3653_1_192 :
    Nat :=
  Nat.add ec27420_3653_1_162 ec27420_3653_1_139

omit hy in
@[reducible] noncomputable def ec27420_3653_1_193 :
    Nat :=
  ec27420_3653_1_5 ec27420_3653_1_192

omit hy in
@[reducible] noncomputable def ec27420_3653_1_198 :
    Nat :=
  Nat.add ec27420_3653_1_159 ec27420_3653_1_161

omit hy in
@[reducible] noncomputable def ec27420_3653_1_200 :
    Nat :=
  ec27420_3653_1_5 ec27420_3653_1_198

omit hy in
theorem ec27420_3653_1_246 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27420_3653_1_69 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec27420_3653_1_21 ec27420_3653_1_95 (Nat.add ec27420_3653_1_42 ec27420_3653_1_53) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27420_3653_1_69 (nat_lit 0) (ec27420_3653_1_24 ec27420_3653_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec27420_3653_1_118) (ec27420_3653_1_120 ec27420_3653_1_2 ec27420_3653_1_69 ec27420_3653_1_40 ec27420_3653_1_116) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27420_3653_1_118 ec27420_3653_1_42 ec27420_3653_1_53 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27420_3653_1_118 ec27420_3653_1_35 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27420_3653_1_118 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27420_3653_1_25 (nat_lit 0) ec27420_3653_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec27420_3653_1_118) (ec27420_3653_1_117 (nat_lit 1) ec27420_3653_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec27420_3653_1_189) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27420_3653_1_118 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec27420_3653_1_25) ec27420_3653_1_69 ec27420_3653_1_37 ec27420_3653_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27420_3653_1_118 ec27420_3653_1_25 ec27420_3653_1_29 (nat_lit 1000000) (ec27420_3653_1_120 (nat_lit 1) ec27420_3653_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec27420_3653_1_189)) (ec27420_3653_1_117 ec27420_3653_1_2 ec27420_3653_1_69 ec27420_3653_1_40 ec27420_3653_1_116) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec27420_3653_1_69 ec27420_3653_1_25 Bool.false (nat_lit 1000000) (nat_lit 0) ec27420_3653_1_67)))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


