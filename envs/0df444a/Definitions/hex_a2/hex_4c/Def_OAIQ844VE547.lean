-- Prove2me | Definitions.hex_a2.hex_4c.Def_OAIQ844VE547
-- name    : OAIQ844VE547
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T06:12:05.213239+00:00
-- url     : https://prove2.me/theorems/a24c5ba1-50d6-52c4-8138-3dc163daf5a7
-- title:
--   Definitions bundle OAIQ844VE547 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 94 declarations of OpenAI's Lean: 2 definitions and 92 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_490`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1491`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ElementaryTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ElementaryTransport.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE531`, `OAIQ844VE532`, `OAIQ844VE533` and `OAIQ844VE534` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE557`, `OAIQ844VE558` and `OAIQ844VE561`.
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
import Definitions.hex_b6.hex_13.Def_OAIQ844VE531
import Definitions.hex_2a.hex_78.Def_OAIQ844VE532
import Definitions.hex_0a.hex_67.Def_OAIQ844VE533
import Definitions.hex_87.hex_57.Def_OAIQ844VE534

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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
@[reducible] noncomputable def ec85815_5526_1_1491 :
    Nat :=
  Nat.add ec85815_5526_1_1114 ec85815_5526_1_1118

omit hf hc in
theorem ec85815_5526_1_2146 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_5526_1_71)) (Nat.mul (nat_lit 6) ec85815_5526_1_1331) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2033 P C i ec85815_5526_1_71 ec85815_5526_1_1331 (nat_lit 6) (ec85815_5526_1_2031 P C i ec85815_5526_1_860 ec85815_5526_1_71 (ec85815_5526_1_2008 P C i) (ec85815_5526_1_2118 P C i))

omit hf hc in
theorem ec85815_5526_1_2159 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) ec85815_5526_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 ec85815_5526_1_836) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i ec85815_5526_1_836 ec85815_5526_1_65 (ec85815_5526_1_2002 P C i) (ec85815_5526_1_2125 P C i)

omit hf hc in
theorem ec85815_5526_1_2160 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 ec85815_5526_1_836) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2031 P C i ec85815_5526_1_836 ec85815_5526_1_65 (ec85815_5526_1_2002 P C i) (ec85815_5526_1_2125 P C i)

omit hf hc in
theorem ec85815_5526_1_2174 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_70) ec85815_5526_1_1341 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5526_1_144 ec85815_5526_1_70)) (Nat.add ec85815_5526_1_1348 ec85815_5526_1_1341) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2042 P C i ec85815_5526_1_144 ec85815_5526_1_70 ec85815_5526_1_1348 ec85815_5526_1_1341 (ec85815_5526_1_2146 P C i)

omit hf hc in
theorem ec85815_5526_1_2189 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) ec85815_5526_1_594 ec85815_5526_1_1296 → @Eq.{1} Real ec85815_5526_1_594 ec85815_5526_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1324 ec85815_5526_1_1296) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2040 P C i ec85815_5526_1_65 ec85815_5526_1_594 ec85815_5526_1_1324 ec85815_5526_1_1296 (ec85815_5526_1_2160 P C i)

omit hf hc in
theorem ec85815_5526_1_2194 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real ec85815_5526_1_70 ec85815_5526_1_132 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1379 ec85815_5526_1_1346) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2040 P C i ec85815_5526_1_132 ec85815_5526_1_70 ec85815_5526_1_1379 ec85815_5526_1_1346 (ec85815_5526_1_2033 P C i ec85815_5526_1_66 ec85815_5526_1_1362 (nat_lit 6) (ec85815_5526_1_2031 P C i ec85815_5526_1_899 ec85815_5526_1_66 (ec85815_5526_1_2014 P C i) (ec85815_5526_1_2032 P C i))) (ec85815_5526_1_2028 P C i ec85815_5526_1_890 ec85815_5526_1_70 (ec85815_5526_1_2011 P C i) (ec85815_5526_1_2109 P C i))

omit hf hc in
theorem ec85815_5526_1_2195 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1379 ec85815_5526_1_1346) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2194 P C i ec85815_5526_1_199

omit hf hc in
theorem ec85815_5526_1_2224 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.mul (Nat.succ (nat_lit 1140326399)) ec85815_5526_1_1676) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2035 P C i ec85815_5526_1_1676 Bool.false (nat_lit 1140326399) (ec85815_5526_1_2195 P C i)

omit hf hc in
theorem ec85815_5526_1_2248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) ec85815_5526_1_594 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 ec85815_5526_1_789) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i ec85815_5526_1_789 ec85815_5526_1_594 (ec85815_5526_1_1977 P C i) (ec85815_5526_1_2207 P C i)

omit hf hc in
theorem ec85815_5526_1_2262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) ec85815_5526_1_1585 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1680 ec85815_5526_1_1585) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2039 P C i ec85815_5526_1_1680 ec85815_5526_1_1585 Bool.false Bool.false (ec85815_5526_1_2224 P C i)

omit hf hc in
theorem ec85815_5526_1_2299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (ec85815_5526_1_633 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 ec85815_5526_1_764) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i ec85815_5526_1_764 (ec85815_5526_1_633 P) (ec85815_5526_1_1948 P C i) (ec85815_5526_1_2247 P C i)

omit hf hc in
theorem ec85815_5526_1_2300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_633 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 ec85815_5526_1_764) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2031 P C i ec85815_5526_1_764 (ec85815_5526_1_633 P) (ec85815_5526_1_1948 P C i) (ec85815_5526_1_2247 P C i)

omit hf hc in
theorem ec85815_5526_1_2302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5526_1_144 ec85815_5526_1_70)) (Nat.add ec85815_5526_1_1348 ec85815_5526_1_1341) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2174 P C i (ec85815_5526_1_2031 P C i ec85815_5526_1_890 ec85815_5526_1_70 (ec85815_5526_1_2011 P C i) (ec85815_5526_1_2109 P C i))

omit hf hc in
theorem ec85815_5526_1_2346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (ec85815_5526_1_691 P) ec85815_5526_1_1284 → @Eq.{1} Real (ec85815_5526_1_691 P) (ec85815_5526_1_633 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1291 ec85815_5526_1_1284) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2040 P C i (ec85815_5526_1_633 P) (ec85815_5526_1_691 P) ec85815_5526_1_1291 ec85815_5526_1_1284 (ec85815_5526_1_2300 P C i)

omit hf hc in
theorem ec85815_5526_1_2347 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) ec85815_5526_1_65 ec85815_5526_1_1321 → @Eq.{1} Real ec85815_5526_1_65 ec85815_5526_1_361 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1664 ec85815_5526_1_1321) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2040 P C i ec85815_5526_1_361 ec85815_5526_1_65 ec85815_5526_1_1664 ec85815_5526_1_1321 (ec85815_5526_1_2302 P C i)

omit hf hc in
theorem ec85815_5526_1_2360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_691 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 ec85815_5526_1_744) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2031 P C i ec85815_5526_1_744 (ec85815_5526_1_691 P) (ec85815_5526_1_1934 P C i) (ec85815_5526_1_2301 P C i)

omit hf hc in
theorem ec85815_5526_1_2362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (ec85815_5526_1_691 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 ec85815_5526_1_744) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i ec85815_5526_1_744 (ec85815_5526_1_691 P) (ec85815_5526_1_1934 P C i) (ec85815_5526_1_2301 P C i)

omit hf hc in
theorem ec85815_5526_1_2405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_78 P)) ec85815_5526_1_1188 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_691 P) (ec85815_5526_1_78 P))) (Nat.add ec85815_5526_1_1279 ec85815_5526_1_1188) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2042 P C i (ec85815_5526_1_691 P) (ec85815_5526_1_78 P) ec85815_5526_1_1279 ec85815_5526_1_1188 (ec85815_5526_1_2360 P C i)

omit hf hc in
theorem ec85815_5526_1_2421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_650 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 ec85815_5526_1_723) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2031 P C i ec85815_5526_1_723 (ec85815_5526_1_650 P) (ec85815_5526_1_1914 P C i) (ec85815_5526_1_2361 P C i)

omit hf hc in
theorem ec85815_5526_1_2423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (ec85815_5526_1_650 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 ec85815_5526_1_723) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i ec85815_5526_1_723 (ec85815_5526_1_650 P) (ec85815_5526_1_1914 P C i) (ec85815_5526_1_2361 P C i)

omit hf hc in
theorem ec85815_5526_1_2456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 399) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec85815_5526_1_1082 → @Eq.{1} Real (ec85815_5526_1_650 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 399) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1274 ec85815_5526_1_1082) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2038 P C i (ec85815_5526_1_650 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 399) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec85815_5526_1_1274 ec85815_5526_1_1082 (ec85815_5526_1_2421 P C i)

omit hf hc in
theorem ec85815_5526_1_2461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_134) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_704 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1983 P C f i (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 233322683185623430736093904924)) (ec85815_5526_1_2442 P C f i)

omit hf hc in
theorem ec85815_5526_1_2463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (ec85815_5526_1_644 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 ec85815_5526_1_698) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i ec85815_5526_1_698 (ec85815_5526_1_644 P) (ec85815_5526_1_1903 P C i) (ec85815_5526_1_2422 P C i)

omit hf hc in
theorem ec85815_5526_1_2464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_644 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 ec85815_5526_1_698) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2031 P C i ec85815_5526_1_698 (ec85815_5526_1_644 P) (ec85815_5526_1_1903 P C i) (ec85815_5526_1_2422 P C i)

omit hf hc in
theorem ec85815_5526_1_2482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec85815_5526_1_134)) (Nat.mul (nat_lit 18446744073709551616) ec85815_5526_1_721) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1991 P C f i ec85815_5526_1_134 ec85815_5526_1_721 (nat_lit 18446744073709551616) (ec85815_5526_1_2461 P C f i)

omit hf hc in
theorem ec85815_5526_1_2497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec85815_5526_1_1081 → @Eq.{1} Real (ec85815_5526_1_644 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1260 ec85815_5526_1_1081) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2038 P C i (ec85815_5526_1_644 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec85815_5526_1_1260 ec85815_5526_1_1081 (ec85815_5526_1_2464 P C i)

omit hf hc in
theorem ec85815_5526_1_2504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (ec85815_5526_1_701 P) ec85815_5526_1_1124 → @LT.lt.{0} Real Real.instLT ec85815_5526_1_200 (ec85815_5526_1_701 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_742 ec85815_5526_1_1124) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1987 P C f i ec85815_5526_1_200 (ec85815_5526_1_701 P) ec85815_5526_1_742 ec85815_5526_1_1124 (ec85815_5526_1_2482 P C f i)

omit hf hc in
theorem ec85815_5526_1_2543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (ec85815_5526_1_290 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 ec85815_5526_1_646) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i ec85815_5526_1_646 (ec85815_5526_1_290 P C) (ec85815_5526_1_1884 P C i) (ec85815_5526_1_2506 P C i)

omit hf hc in
theorem ec85815_5526_1_2548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real ec85815_5526_1_594 ec85815_5526_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1324 ec85815_5526_1_1296) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2189 P C i (ec85815_5526_1_2248 P C i)

omit hf hc in
theorem ec85815_5526_1_2549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1324 ec85815_5526_1_1296) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2548 P C i ec85815_5526_1_911

omit hf hc in
theorem ec85815_5526_1_2556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT ec85815_5526_1_200 (ec85815_5526_1_701 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_742 ec85815_5526_1_1124) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2504 P C f i (ec85815_5526_1_1983 P C f i ec85815_5526_1_680 (ec85815_5526_1_684 P) (ec85815_5526_1_1947 P C f i) (ec85815_5526_1_1981 P C f i))

omit hf hc in
theorem ec85815_5526_1_2565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (ec85815_5526_1_291 P i) ec85815_5526_1_1241 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_290 P C) (ec85815_5526_1_291 P i)) (Nat.add ec85815_5526_1_1238 ec85815_5526_1_1241) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2041 P C i (ec85815_5526_1_290 P C) (ec85815_5526_1_291 P i) ec85815_5526_1_1238 ec85815_5526_1_1241 (ec85815_5526_1_2543 P C i)

omit hf hc in
theorem ec85815_5526_1_2574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.mul (Nat.succ (nat_lit 1140326399)) ec85815_5526_1_1638) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2035 P C i ec85815_5526_1_1638 Bool.false (nat_lit 1140326399) (ec85815_5526_1_2549 P C i)

omit hf hc in
theorem ec85815_5526_1_2577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_557 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 ec85815_5526_1_626) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2031 P C i ec85815_5526_1_626 (ec85815_5526_1_557 P C i) (ec85815_5526_1_1876 P C) (ec85815_5526_1_2544 P C i)

omit hf hc in
theorem ec85815_5526_1_2589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real ec85815_5526_1_65 ec85815_5526_1_361 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1664 ec85815_5526_1_1321) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2347 P C i (ec85815_5526_1_2159 P C i)

omit hf hc in
theorem ec85815_5526_1_2590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1664 ec85815_5526_1_1321) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2589 P C i ec85815_5526_1_370

omit hf hc in
theorem ec85815_5526_1_2603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_290 P C) (ec85815_5526_1_291 P i)) ec85815_5526_1_1590 → @Eq.{1} Real (ec85815_5526_1_557 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_290 P C) (ec85815_5526_1_291 P i)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1223 ec85815_5526_1_1590) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2038 P C i (ec85815_5526_1_557 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_290 P C) (ec85815_5526_1_291 P i)) ec85815_5526_1_1223 ec85815_5526_1_1590 (ec85815_5526_1_2577 P C i)

omit hf hc in
theorem ec85815_5526_1_2605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) ec85815_5526_1_1784 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1645 ec85815_5526_1_1784) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2039 P C i ec85815_5526_1_1645 ec85815_5526_1_1784 Bool.false Bool.false (ec85815_5526_1_2574 P C i)

omit hf hc in
theorem ec85815_5526_1_2606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_783 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 ec85815_5526_1_598) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2031 P C i ec85815_5526_1_598 (ec85815_5526_1_783 P) (ec85815_5526_1_1856 P C) (ec85815_5526_1_2576 P C i)

omit hf hc in
theorem ec85815_5526_1_2608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (ec85815_5526_1_783 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 ec85815_5526_1_598) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i ec85815_5526_1_598 (ec85815_5526_1_783 P) (ec85815_5526_1_1856 P C) (ec85815_5526_1_2576 P C i)

omit hf hc in
theorem ec85815_5526_1_2617 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.mul (Nat.succ (nat_lit 1140326399)) ec85815_5526_1_1782) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2035 P C i ec85815_5526_1_1782 Bool.false (nat_lit 1140326399) (ec85815_5526_1_2590 P C i)

omit hf hc in
theorem ec85815_5526_1_2625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_189 P C)) ec85815_5526_1_1152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_783 P) (ec85815_5526_1_189 P C))) (Nat.add ec85815_5526_1_1214 ec85815_5526_1_1152) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2042 P C i (ec85815_5526_1_783 P) (ec85815_5526_1_189 P C) ec85815_5526_1_1214 ec85815_5526_1_1152 (ec85815_5526_1_2606 P C i)

omit hf hc in
theorem ec85815_5526_1_2631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (ec85815_5526_1_937 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 ec85815_5526_1_583) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i ec85815_5526_1_583 (ec85815_5526_1_937 P C) (ec85815_5526_1_1828 P C) (ec85815_5526_1_2607 P C i)

omit hf hc in
theorem ec85815_5526_1_2650 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_78 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 ec85815_5526_1_552) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2031 P C i ec85815_5526_1_552 (ec85815_5526_1_78 P) (ec85815_5526_1_1812 P C) (ec85815_5526_1_2630 P C i)

omit hf hc in
theorem ec85815_5526_1_2651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (ec85815_5526_1_78 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 ec85815_5526_1_552) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i ec85815_5526_1_552 (ec85815_5526_1_78 P) (ec85815_5526_1_1812 P C) (ec85815_5526_1_2630 P C i)

omit hf hc in
theorem ec85815_5526_1_2670 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (ec85815_5526_1_686 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 ec85815_5526_1_524) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i ec85815_5526_1_524 (ec85815_5526_1_686 P) (ec85815_5526_1_1789 P C) (ec85815_5526_1_2649 P C i)

omit hf hc in
theorem ec85815_5526_1_2672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_686 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 ec85815_5526_1_524) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2031 P C i ec85815_5526_1_524 (ec85815_5526_1_686 P) (ec85815_5526_1_1789 P C) (ec85815_5526_1_2649 P C i)

omit hf hc in
theorem ec85815_5526_1_2691 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (ec85815_5526_1_78 P) ec85815_5526_1_1190 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_686 P) (ec85815_5526_1_78 P)) (Nat.add ec85815_5526_1_1185 ec85815_5526_1_1190) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2041 P C i (ec85815_5526_1_686 P) (ec85815_5526_1_78 P) ec85815_5526_1_1185 ec85815_5526_1_1190 (ec85815_5526_1_2670 P C i)

omit hf hc in
theorem ec85815_5526_1_2693 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (ec85815_5526_1_650 P) ec85815_5526_1_1269 → @Eq.{1} Real (ec85815_5526_1_686 P) (ec85815_5526_1_650 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1181 ec85815_5526_1_1269) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2038 P C i (ec85815_5526_1_686 P) (ec85815_5526_1_650 P) ec85815_5526_1_1181 ec85815_5526_1_1269 (ec85815_5526_1_2672 P C i)

omit hf hc in
theorem ec85815_5526_1_2698 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_781 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 ec85815_5526_1_502) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2031 P C i ec85815_5526_1_502 (ec85815_5526_1_781 P) (ec85815_5526_1_1736 P C) (ec85815_5526_1_2671 P C i)

omit hf hc in
theorem ec85815_5526_1_2713 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5526_1_691 P) (ec85815_5526_1_633 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1291 ec85815_5526_1_1284) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2346 P C i (ec85815_5526_1_2362 P C i)

omit hf hc in
theorem ec85815_5526_1_2714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1291 ec85815_5526_1_1284) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2713 P C i (ec85815_5526_1_668 P)

omit hf hc in
theorem ec85815_5526_1_2718 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (ec85815_5526_1_189 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 ec85815_5526_1_462) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i ec85815_5526_1_462 (ec85815_5526_1_189 P C) (ec85815_5526_1_1706 P C) (ec85815_5526_1_2696 P C i)

omit hf hc in
theorem ec85815_5526_1_2720 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_189 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 ec85815_5526_1_462) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2031 P C i ec85815_5526_1_462 (ec85815_5526_1_189 P C) (ec85815_5526_1_1706 P C) (ec85815_5526_1_2696 P C i)

omit hf hc in
theorem ec85815_5526_1_2723 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_686 P) (ec85815_5526_1_78 P)) ec85815_5526_1_1534 → @Eq.{1} Real (ec85815_5526_1_781 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_686 P) (ec85815_5526_1_78 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1164 ec85815_5526_1_1534) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2038 P C i (ec85815_5526_1_781 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_686 P) (ec85815_5526_1_78 P)) ec85815_5526_1_1164 ec85815_5526_1_1534 (ec85815_5526_1_2698 P C i)

omit hf hc in
theorem ec85815_5526_1_2739 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) ec85815_5526_1_1549 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1621 ec85815_5526_1_1549) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2039 P C i ec85815_5526_1_1621 ec85815_5526_1_1549 Bool.false Bool.false (ec85815_5526_1_2714 P C i)

omit hf hc in
theorem ec85815_5526_1_2744 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_683 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 ec85815_5526_1_443) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2031 P C i ec85815_5526_1_443 (ec85815_5526_1_683 P) (ec85815_5526_1_1608 P C) (ec85815_5526_1_2719 P C i)

omit hf hc in
theorem ec85815_5526_1_2746 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (ec85815_5526_1_683 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 ec85815_5526_1_443) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i ec85815_5526_1_443 (ec85815_5526_1_683 P) (ec85815_5526_1_1608 P C) (ec85815_5526_1_2719 P C i)

omit hf hc in
theorem ec85815_5526_1_2767 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_845 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 ec85815_5526_1_392) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2031 P C i ec85815_5526_1_392 (ec85815_5526_1_845 P C) (ec85815_5526_1_1441 P) (ec85815_5526_1_2745 P C i)

omit hf hc in
theorem ec85815_5526_1_2768 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (ec85815_5526_1_189 P C) ec85815_5526_1_1155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_683 P) (ec85815_5526_1_189 P C)) (Nat.add ec85815_5526_1_1131 ec85815_5526_1_1155) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2041 P C i (ec85815_5526_1_683 P) (ec85815_5526_1_189 P C) ec85815_5526_1_1131 ec85815_5526_1_1155 (ec85815_5526_1_2746 P C i)

omit hf hc in
theorem ec85815_5526_1_2769 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (ec85815_5526_1_644 P) ec85815_5526_1_1258 → @Eq.{1} Real (ec85815_5526_1_683 P) (ec85815_5526_1_644 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1132 ec85815_5526_1_1258) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2038 P C i (ec85815_5526_1_683 P) (ec85815_5526_1_644 P) ec85815_5526_1_1132 ec85815_5526_1_1258 (ec85815_5526_1_2744 P C i)

omit hf hc in
theorem ec85815_5526_1_2792 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_683 P) (ec85815_5526_1_189 P C)) ec85815_5526_1_1513 → @Eq.{1} Real (ec85815_5526_1_845 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_683 P) (ec85815_5526_1_189 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1129 ec85815_5526_1_1513) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2038 P C i (ec85815_5526_1_845 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_683 P) (ec85815_5526_1_189 P C)) ec85815_5526_1_1129 ec85815_5526_1_1513 (ec85815_5526_1_2767 P C i)

omit hf hc in
theorem ec85815_5526_1_2949 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_290 P C) (ec85815_5526_1_291 P i)) (Nat.add ec85815_5526_1_1238 ec85815_5526_1_1241) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2565 P C i (ec85815_5526_1_2508 P C i)

omit hf hc in
theorem ec85815_5526_1_2962 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_691 P) (ec85815_5526_1_78 P))) (Nat.add ec85815_5526_1_1279 ec85815_5526_1_1188) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2405 P C i (ec85815_5526_1_2650 P C i)

omit hf hc in
theorem ec85815_5526_1_2971 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (ec85815_5526_1_783 P) ec85815_5526_1_1216 → @Eq.{1} Real (ec85815_5526_1_783 P) (ec85815_5526_1_733 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1580 ec85815_5526_1_1216) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2040 P C i (ec85815_5526_1_733 P) (ec85815_5526_1_783 P) ec85815_5526_1_1580 ec85815_5526_1_1216 (ec85815_5526_1_2962 P C i)

omit hf hc in
theorem ec85815_5526_1_2989 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5526_1_686 P) (ec85815_5526_1_650 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1181 ec85815_5526_1_1269) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2693 P C i (ec85815_5526_1_2423 P C i)

omit hf hc in
theorem ec85815_5526_1_2991 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1181 ec85815_5526_1_1269) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2989 P C i (ec85815_5526_1_663 P).2

omit hf hc in
theorem ec85815_5526_1_3003 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) ec85815_5526_1_1781 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1568 ec85815_5526_1_1781) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2039 P C i ec85815_5526_1_1568 ec85815_5526_1_1781 Bool.false Bool.false (ec85815_5526_1_2991 P C i)

omit hf hc in
theorem ec85815_5526_1_3009 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1645 ec85815_5526_1_1784) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2605 P C i (ec85815_5526_1_2617 P C i)

omit hf hc in
theorem ec85815_5526_1_3027 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5526_1_683 P) (ec85815_5526_1_644 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1132 ec85815_5526_1_1258) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2769 P C i (ec85815_5526_1_2463 P C i)

omit hf hc in
theorem ec85815_5526_1_3028 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1132 ec85815_5526_1_1258) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3027 P C i (ec85815_5526_1_654 P).2

omit hf hc in
theorem ec85815_5526_1_3061 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_783 P) (ec85815_5526_1_189 P C))) (Nat.add ec85815_5526_1_1214 ec85815_5526_1_1152) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2625 P C i (ec85815_5526_1_2720 P C i)

omit hf hc in
theorem ec85815_5526_1_3062 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_686 P) (ec85815_5526_1_78 P)) (Nat.add ec85815_5526_1_1185 ec85815_5526_1_1190) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2691 P C i (ec85815_5526_1_2651 P C i)

omit hf hc in
theorem ec85815_5526_1_3071 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (ec85815_5526_1_937 P C) ec85815_5526_1_1209 → @Eq.{1} Real (ec85815_5526_1_937 P C) (ec85815_5526_1_895 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1532 ec85815_5526_1_1209) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2040 P C i (ec85815_5526_1_895 P C) (ec85815_5526_1_937 P C) ec85815_5526_1_1532 ec85815_5526_1_1209 (ec85815_5526_1_3061 P C i)

omit hf hc in
theorem ec85815_5526_1_3099 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_683 P) (ec85815_5526_1_189 P C)) (Nat.add ec85815_5526_1_1131 ec85815_5526_1_1155) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2768 P C i (ec85815_5526_1_2718 P C i)

omit hf hc in
theorem ec85815_5526_1_3120 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5526_1_557 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_290 P C) (ec85815_5526_1_291 P i)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1223 ec85815_5526_1_1590) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2603 P C i (ec85815_5526_1_2949 P C i)

omit hf hc in
theorem ec85815_5526_1_3134 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5526_1_783 P) (ec85815_5526_1_733 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1580 ec85815_5526_1_1216) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2971 P C i (ec85815_5526_1_2608 P C i)

omit hf hc in
theorem ec85815_5526_1_3135 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1580 ec85815_5526_1_1216) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3134 P C i (ec85815_5526_1_1586 P)

omit hf hc in
theorem ec85815_5526_1_3222 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5526_1_937 P C) (ec85815_5526_1_895 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1532 ec85815_5526_1_1209) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3071 P C i (ec85815_5526_1_2631 P C i)

omit hf hc in
theorem ec85815_5526_1_3223 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1532 ec85815_5526_1_1209) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3222 P C i (ec85815_5526_1_1762 P C)

omit hf hc in
theorem ec85815_5526_1_3235 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5526_1_781 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_686 P) (ec85815_5526_1_78 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1164 ec85815_5526_1_1534) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2723 P C i (ec85815_5526_1_3062 P C i)

omit hf hc in
theorem ec85815_5526_1_3239 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1164 ec85815_5526_1_1534) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3235 P C i ((ec85815_5526_1_715 P).2.2.2.2.2.2.2.2.2.2.1 ((ec85815_5526_1_715 P).1 (ec85815_5526_1_663 P).1 (ec85815_5526_1_1094 P)))

omit hf hc in
theorem ec85815_5526_1_3244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) ec85815_5526_1_1727 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1698 ec85815_5526_1_1727) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2039 P C i ec85815_5526_1_1698 ec85815_5526_1_1727 Bool.false Bool.false (ec85815_5526_1_3239 P C i)

omit hf hc in
theorem ec85815_5526_1_3264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_742 ec85815_5526_1_1124) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2556 P C f i (ec85815_5526_1_3172 P)

omit hf hc in
theorem ec85815_5526_1_3268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.mul (Nat.succ (nat_lit 3162111999)) ec85815_5526_1_1361) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1985 P C f i ec85815_5526_1_1361 Bool.true (nat_lit 3162111999) (ec85815_5526_1_3264 P C f i)

omit hf hc in
theorem ec85815_5526_1_3269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5526_1_845 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_683 P) (ec85815_5526_1_189 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1129 ec85815_5526_1_1513) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2792 P C i (ec85815_5526_1_3099 P C i)

omit hf hc in
theorem ec85815_5526_1_3270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1129 ec85815_5526_1_1513) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3269 P C i ((ec85815_5526_1_750 P C).2.2.2.2.2.2.2.2.2.2.1 ((ec85815_5526_1_750 P C).1 (ec85815_5526_1_654 P).1 (ec85815_5526_1_1048 P C)))

omit hf hc in
theorem ec85815_5526_1_3274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) ec85815_5526_1_1855 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1666 ec85815_5526_1_1855) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2039 P C i ec85815_5526_1_1666 ec85815_5526_1_1855 Bool.false Bool.false (ec85815_5526_1_3270 P C i)

omit hf hc in
theorem ec85815_5526_1_3376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1698 ec85815_5526_1_1727) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3244 P C i (ec85815_5526_1_3135 P C i)

omit hf hc in
theorem ec85815_5526_1_3421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1666 ec85815_5526_1_1855) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3274 P C i (ec85815_5526_1_3376 P C i)

omit hf hc in
theorem ec85815_5526_1_3423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) ec85815_5526_1_1923 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1902 ec85815_5526_1_1923) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2039 P C i ec85815_5526_1_1902 ec85815_5526_1_1923 Bool.false Bool.true (ec85815_5526_1_3421 P C i)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ElementaryTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary transport on padded encodings

A corrected Hermite move yields transports in both directions on
the padded lists, with congruence at every helper.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad

open ABC.Effective.Fold (Tiny reduceHom_reduce reduceHom_simple)
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder Real

variable {P : ProbeParameters} {C : Setup P} {L f : ℝ}
variable (b : Pad C L) (A : SamplingPattern C f)

attribute [local instance] s_ne_zero

@[reducible] noncomputable def ec82752_1634_1_490 :
    Nat :=
  ec82752_1634_1_372 ec82752_1634_1_196

theorem ec82752_1634_1_1922 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (ec82752_1634_1_4 P)) {a₁ a₂ : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P} (f : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)), @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) a₁ a₂ → @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) (f a₁) (f a₂) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (ec82752_1634_1_4 P)) ↦ @ec82752_1634_1_49 P (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end


