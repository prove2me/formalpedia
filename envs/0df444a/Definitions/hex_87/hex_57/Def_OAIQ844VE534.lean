-- Prove2me | Definitions.hex_87.hex_57.Def_OAIQ844VE534
-- name    : OAIQ844VE534
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T05:52:50.770926+00:00
-- url     : https://prove2.me/theorems/87576939-ef15-5295-98d1-1ac51ba64b76
-- title:
--   Definitions bundle OAIQ844VE534 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 95 declarations of OpenAI's Lean: 1 definition and 94 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_372`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ElementaryTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ElementaryTransport.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE520`, `OAIQ844VE522`, `OAIQ844VE523` and `OAIQ844VE524` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE544`, `OAIQ844VE546`, `OAIQ844VE547`, `OAIQ844VE548` and `OAIQ844VE549`.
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
import Definitions.hex_6f.hex_7b.Def_OAIQ844VE520
import Definitions.hex_41.hex_c2.Def_OAIQ844VE522
import Definitions.hex_e6.hex_72.Def_OAIQ844VE523
import Definitions.hex_1c.hex_d5.Def_OAIQ844VE524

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
theorem ec85815_5526_1_2109 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_899 (ec85815_5526_1_2014 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_899 ec85815_5526_1_66 (ec85815_5526_1_2014 P C i) (ec85815_5526_1_2032 P C i)

omit hf hc in
theorem ec85815_5526_1_2118 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_890 (ec85815_5526_1_2011 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_890 ec85815_5526_1_70 (ec85815_5526_1_2011 P C i) (ec85815_5526_1_2109 P C i)

omit hf hc in
theorem ec85815_5526_1_2125 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_860 (ec85815_5526_1_2008 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_860 ec85815_5526_1_71 (ec85815_5526_1_2008 P C i) (ec85815_5526_1_2118 P C i)

omit hf hc in
theorem ec85815_5526_1_2161 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_836 (ec85815_5526_1_2002 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_836 ec85815_5526_1_65 (ec85815_5526_1_2002 P C i) (ec85815_5526_1_2125 P C i)

omit hf hc in
theorem ec85815_5526_1_2185 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_633 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_704 ec85815_5526_1_523) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1983 P C f i ec85815_5526_1_523 (ec85815_5526_1_633 P) (ec85815_5526_1_1841 P C) (ec85815_5526_1_2163 P C f i)

omit hf hc in
theorem ec85815_5526_1_2186 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (ec85815_5526_1_633 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_704 ec85815_5526_1_523) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1979 P C f i ec85815_5526_1_523 (ec85815_5526_1_633 P) (ec85815_5526_1_1841 P C) (ec85815_5526_1_2163 P C f i)

omit hf hc in
theorem ec85815_5526_1_2207 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_826 (ec85815_5526_1_1997 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_826 (ec85815_5526_1_152 P) (ec85815_5526_1_1997 P C i) (ec85815_5526_1_2161 P C i)

omit hf hc in
theorem ec85815_5526_1_2214 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (ec85815_5526_1_691 P) ec85815_5526_1_929 → @Eq.{1} Real (ec85815_5526_1_691 P) (ec85815_5526_1_633 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_955 ec85815_5526_1_929) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1986 P C f i (ec85815_5526_1_633 P) (ec85815_5526_1_691 P) ec85815_5526_1_955 ec85815_5526_1_929 (ec85815_5526_1_2185 P C f i)

omit hf hc in
theorem ec85815_5526_1_2219 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (ec85815_5526_1_691 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_704 ec85815_5526_1_503) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1979 P C f i ec85815_5526_1_503 (ec85815_5526_1_691 P) (ec85815_5526_1_1816 P C) (ec85815_5526_1_2184 P C f i)

omit hf hc in
theorem ec85815_5526_1_2221 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_691 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_704 ec85815_5526_1_503) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1983 P C f i ec85815_5526_1_503 (ec85815_5526_1_691 P) (ec85815_5526_1_1816 P C) (ec85815_5526_1_2184 P C f i)

omit hf hc in
theorem ec85815_5526_1_2236 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_78 P)) ec85815_5526_1_818 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_691 P) (ec85815_5526_1_78 P))) (Nat.add ec85815_5526_1_918 ec85815_5526_1_818) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1994 P C f i (ec85815_5526_1_691 P) (ec85815_5526_1_78 P) ec85815_5526_1_918 ec85815_5526_1_818 (ec85815_5526_1_2221 P C f i)

omit hf hc in
theorem ec85815_5526_1_2238 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_783 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_704 ec85815_5526_1_469) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1983 P C f i ec85815_5526_1_469 (ec85815_5526_1_783 P) (ec85815_5526_1_1791 P C) (ec85815_5526_1_2220 P C f i)

omit hf hc in
theorem ec85815_5526_1_2240 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (ec85815_5526_1_783 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_704 ec85815_5526_1_469) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1979 P C f i ec85815_5526_1_469 (ec85815_5526_1_783 P) (ec85815_5526_1_1791 P C) (ec85815_5526_1_2220 P C f i)

omit hf hc in
theorem ec85815_5526_1_2247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_789 (ec85815_5526_1_1977 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_789 ec85815_5526_1_594 (ec85815_5526_1_1977 P C i) (ec85815_5526_1_2207 P C i)

omit hf hc in
theorem ec85815_5526_1_2261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i)) (ec85815_5526_1_638 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_772 ec85815_5526_1_520) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1960 P C f i ec85815_5526_1_520 (ec85815_5526_1_638 P) (ec85815_5526_1_1766 P C f i) (ec85815_5526_1_2228 P C f i)

omit hf hc in
theorem ec85815_5526_1_2264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_189 P C)) ec85815_5526_1_1112 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_783 P) (ec85815_5526_1_189 P C))) (Nat.add ec85815_5526_1_907 ec85815_5526_1_1112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1994 P C f i (ec85815_5526_1_783 P) (ec85815_5526_1_189 P C) ec85815_5526_1_907 ec85815_5526_1_1112 (ec85815_5526_1_2238 P C f i)

omit hf hc in
theorem ec85815_5526_1_2265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (ec85815_5526_1_937 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_704 ec85815_5526_1_458) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1979 P C f i ec85815_5526_1_458 (ec85815_5526_1_937 P C) (ec85815_5526_1_1725 P C) (ec85815_5526_1_2239 P C f i)

omit hf hc in
theorem ec85815_5526_1_2266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_937 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_704 ec85815_5526_1_458) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1983 P C f i ec85815_5526_1_458 (ec85815_5526_1_937 P C) (ec85815_5526_1_1725 P C) (ec85815_5526_1_2239 P C f i)

omit hf hc in
theorem ec85815_5526_1_2289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5526_1_937 P C))) (Nat.mul (nat_lit 65536) ec85815_5526_1_882) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1991 P C f i (ec85815_5526_1_937 P C) ec85815_5526_1_882 (nat_lit 65536) (ec85815_5526_1_2266 P C f i)

omit hf hc in
theorem ec85815_5526_1_2292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_704 ec85815_5526_1_386) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1979 P C f i ec85815_5526_1_386 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5526_1_1708 P C) (ec85815_5526_1_2267 P C f i)

omit hf hc in
theorem ec85815_5526_1_2301 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_764 (ec85815_5526_1_1948 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_764 (ec85815_5526_1_633 P) (ec85815_5526_1_1948 P C i) (ec85815_5526_1_2247 P C i)

omit hf hc in
theorem ec85815_5526_1_2320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec85815_5526_1_873 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1989 P C f i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5526_1_873 (ec85815_5526_1_2292 P C f i)

omit hf hc in
theorem ec85815_5526_1_2321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 350) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 350) ec85815_5526_1_873) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1993 P C f i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5526_1_873 (nat_lit 350) (ec85815_5526_1_2292 P C f i)

omit hf hc in
theorem ec85815_5526_1_2324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (ec85815_5526_1_1069 P C) ec85815_5526_1_1211 → @LT.lt.{0} Real Real.instLT (ec85815_5526_1_991 P C) (ec85815_5526_1_1069 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_910 ec85815_5526_1_1211) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1987 P C f i (ec85815_5526_1_991 P C) (ec85815_5526_1_1069 P C) ec85815_5526_1_910 ec85815_5526_1_1211 (ec85815_5526_1_2289 P C f i)

omit hf hc in
theorem ec85815_5526_1_2326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (ec85815_5526_1_108 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_704 ec85815_5526_1_329) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1979 P C f i ec85815_5526_1_329 (ec85815_5526_1_108 P) (ec85815_5526_1_1684 P C) (ec85815_5526_1_2290 P C f i)

omit hf hc in
theorem ec85815_5526_1_2348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_64 P))) ec85815_5526_1_889 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1989 P C f i (ec85815_5526_1_64 P) ec85815_5526_1_889 (ec85815_5526_1_2321 P C f i)

omit hf hc in
theorem ec85815_5526_1_2350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (ec85815_5526_1_108 P) ec85815_5526_1_843 → @Eq.{1} Real (ec85815_5526_1_108 P) (ec85815_5526_1_9 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_873 ec85815_5526_1_843) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1986 P C f i (ec85815_5526_1_9 P) (ec85815_5526_1_108 P) ec85815_5526_1_873 ec85815_5526_1_843 (ec85815_5526_1_2320 P C f i)

omit hf hc in
theorem ec85815_5526_1_2356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_78 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_704 ec85815_5526_1_238) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1983 P C f i ec85815_5526_1_238 (ec85815_5526_1_78 P) (ec85815_5526_1_1652 P C) (ec85815_5526_1_2325 P C f i)

omit hf hc in
theorem ec85815_5526_1_2358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (ec85815_5526_1_78 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_704 ec85815_5526_1_238) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1979 P C f i ec85815_5526_1_238 (ec85815_5526_1_78 P) (ec85815_5526_1_1652 P C) (ec85815_5526_1_2325 P C f i)

omit hf hc in
theorem ec85815_5526_1_2361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_744 (ec85815_5526_1_1934 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_744 (ec85815_5526_1_691 P) (ec85815_5526_1_1934 P C i) (ec85815_5526_1_2301 P C i)

omit hf hc in
theorem ec85815_5526_1_2383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (ec85815_5526_1_633 P) ec85815_5526_1_976 → @Eq.{1} Real (ec85815_5526_1_633 P) (ec85815_5526_1_91 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_889 ec85815_5526_1_976) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1986 P C f i (ec85815_5526_1_91 P) (ec85815_5526_1_633 P) ec85815_5526_1_889 ec85815_5526_1_976 (ec85815_5526_1_2348 P C f i)

omit hf hc in
theorem ec85815_5526_1_2385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_783 P) (ec85815_5526_1_189 P C))) (Nat.add ec85815_5526_1_907 ec85815_5526_1_1112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2264 P C f i (ec85815_5526_1_1983 P C f i ec85815_5526_1_643 (ec85815_5526_1_189 P C) (ec85815_5526_1_1942 P C f i) (ec85815_5526_1_2106 P C f i))

omit hf hc in
theorem ec85815_5526_1_2416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (ec85815_5526_1_937 P C) ec85815_5526_1_885 → @Eq.{1} Real (ec85815_5526_1_937 P C) (ec85815_5526_1_895 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1419 ec85815_5526_1_885) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1986 P C f i (ec85815_5526_1_895 P C) (ec85815_5526_1_937 P C) ec85815_5526_1_1419 ec85815_5526_1_885 (ec85815_5526_1_2385 P C f i)

omit hf hc in
theorem ec85815_5526_1_2422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_723 (ec85815_5526_1_1914 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_723 (ec85815_5526_1_650 P) (ec85815_5526_1_1914 P C i) (ec85815_5526_1_2361 P C i)

omit hf hc in
theorem ec85815_5526_1_2443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_704 ec85815_5526_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1983 P C f i ec85815_5526_1_42 ec85815_5526_1_204 ec85815_5526_1_317 (ec85815_5526_1_2417 P C f i)

omit hf hc in
theorem ec85815_5526_1_2462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (ec85815_5526_1_189 P C) ec85815_5526_1_1101 → @LE.le.{0} Real Real.instLE ec85815_5526_1_204 (ec85815_5526_1_189 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_737 ec85815_5526_1_1101) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1990 P C f i ec85815_5526_1_204 (ec85815_5526_1_189 P C) ec85815_5526_1_737 ec85815_5526_1_1101 (ec85815_5526_1_2443 P C f i)

omit hf hc in
theorem ec85815_5526_1_2465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_698 (ec85815_5526_1_1903 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_698 (ec85815_5526_1_644 P) (ec85815_5526_1_1903 P C i) (ec85815_5526_1_2422 P C i)

omit hf hc in
theorem ec85815_5526_1_2506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_675 (ec85815_5526_1_1894 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_675 (ec85815_5526_1_291 P i) (ec85815_5526_1_1894 P C i) (ec85815_5526_1_2465 P C i)

omit hf hc in
theorem ec85815_5526_1_2507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_291 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 ec85815_5526_1_675) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2031 P C i ec85815_5526_1_675 (ec85815_5526_1_291 P i) (ec85815_5526_1_1894 P C i) (ec85815_5526_1_2465 P C i)

omit hf hc in
theorem ec85815_5526_1_2508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (ec85815_5526_1_291 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 ec85815_5526_1_675) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i ec85815_5526_1_675 (ec85815_5526_1_291 P i) (ec85815_5526_1_1894 P C i) (ec85815_5526_1_2465 P C i)

omit hf hc in
theorem ec85815_5526_1_2532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5526_1_691 P) (ec85815_5526_1_633 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_955 ec85815_5526_1_929) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2214 P C f i (ec85815_5526_1_2219 P C f i)

omit hf hc in
theorem ec85815_5526_1_2533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_955 ec85815_5526_1_929) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2532 P C f i (ec85815_5526_1_668 P)

omit hf hc in
theorem ec85815_5526_1_2534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (ec85815_5526_1_781 P) ec85815_5526_1_1157 → @LE.le.{0} Real Real.instLE (ec85815_5526_1_291 P i) (ec85815_5526_1_781 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1243 ec85815_5526_1_1157) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2034 P C i (ec85815_5526_1_291 P i) (ec85815_5526_1_781 P) ec85815_5526_1_1243 ec85815_5526_1_1157 (ec85815_5526_1_2507 P C i)

omit hf hc in
theorem ec85815_5526_1_2542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_290 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 ec85815_5526_1_646) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2031 P C i ec85815_5526_1_646 (ec85815_5526_1_290 P C) (ec85815_5526_1_1884 P C i) (ec85815_5526_1_2506 P C i)

omit hf hc in
theorem ec85815_5526_1_2544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_646 (ec85815_5526_1_1884 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_646 (ec85815_5526_1_290 P C) (ec85815_5526_1_1884 P C i) (ec85815_5526_1_2506 P C i)

omit hf hc in
theorem ec85815_5526_1_2553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5526_1_1392) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1985 P C f i ec85815_5526_1_1392 Bool.false (nat_lit 65535) (ec85815_5526_1_2533 P C f i)

omit hf hc in
theorem ec85815_5526_1_2554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE ec85815_5526_1_204 (ec85815_5526_1_189 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_737 ec85815_5526_1_1101) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2462 P C f i (ec85815_5526_1_1979 P C f i ec85815_5526_1_643 (ec85815_5526_1_189 P C) (ec85815_5526_1_1942 P C f i) (ec85815_5526_1_2106 P C f i))

omit hf hc in
theorem ec85815_5526_1_2555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_737 ec85815_5526_1_1101) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2554 P C f i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec85815_5526_1_134 (ec85815_5526_1_145 P C) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec85815_5526_1_3 P C)).2 (ec85815_5526_1_1048 P C)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

omit hf hc in
theorem ec85815_5526_1_2559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE (ec85815_5526_1_635 P) (ec85815_5526_1_78 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1064 ec85815_5526_1_816) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1990 P C f i (ec85815_5526_1_635 P) (ec85815_5526_1_78 P) ec85815_5526_1_1064 ec85815_5526_1_816 (ec85815_5526_1_1983 P C f i ec85815_5526_1_596 (ec85815_5526_1_635 P) (ec85815_5526_1_1911 P C f i) (ec85815_5526_1_2119 P C f i)) (ec85815_5526_1_2358 P C f i)

omit hf hc in
theorem ec85815_5526_1_2560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1064 ec85815_5526_1_816) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2559 P C f i (ec85815_5526_1_1097 P)

omit hf hc in
theorem ec85815_5526_1_2566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (ec85815_5526_1_845 P C) ec85815_5526_1_1128 → @LE.le.{0} Real Real.instLE (ec85815_5526_1_290 P C) (ec85815_5526_1_845 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1236 ec85815_5526_1_1128) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2034 P C i (ec85815_5526_1_290 P C) (ec85815_5526_1_845 P C) ec85815_5526_1_1236 ec85815_5526_1_1128 (ec85815_5526_1_2542 P C i)

omit hf hc in
theorem ec85815_5526_1_2573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5526_1_1340) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1985 P C f i ec85815_5526_1_1340 Bool.false (nat_lit 65535) (ec85815_5526_1_2555 P C f i)

omit hf hc in
theorem ec85815_5526_1_2575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (ec85815_5526_1_557 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 ec85815_5526_1_626) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i ec85815_5526_1_626 (ec85815_5526_1_557 P C i) (ec85815_5526_1_1876 P C) (ec85815_5526_1_2544 P C i)

omit hf hc in
theorem ec85815_5526_1_2576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_626 (ec85815_5526_1_1876 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_626 (ec85815_5526_1_557 P C i) (ec85815_5526_1_1876 P C) (ec85815_5526_1_2544 P C i)

omit hf hc in
theorem ec85815_5526_1_2580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5526_1_1366) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1985 P C f i ec85815_5526_1_1366 Bool.false (nat_lit 65535) (ec85815_5526_1_2560 P C f i)

omit hf hc in
theorem ec85815_5526_1_2607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_598 (ec85815_5526_1_1856 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_598 (ec85815_5526_1_783 P) (ec85815_5526_1_1856 P C) (ec85815_5526_1_2576 P C i)

omit hf hc in
theorem ec85815_5526_1_2624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5526_1_633 P) (ec85815_5526_1_91 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_889 ec85815_5526_1_976) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2383 P C f i (ec85815_5526_1_2186 P C f i)

omit hf hc in
theorem ec85815_5526_1_2626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_889 ec85815_5526_1_976) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2624 P C f i (ec85815_5526_1_1252 P)

omit hf hc in
theorem ec85815_5526_1_2629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_937 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923 ec85815_5526_1_583) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2031 P C i ec85815_5526_1_583 (ec85815_5526_1_937 P C) (ec85815_5526_1_1828 P C) (ec85815_5526_1_2607 P C i)

omit hf hc in
theorem ec85815_5526_1_2630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_583 (ec85815_5526_1_1828 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_583 (ec85815_5526_1_937 P C) (ec85815_5526_1_1828 P C) (ec85815_5526_1_2607 P C i)

omit hf hc in
theorem ec85815_5526_1_2637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5526_1_1360) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1985 P C f i ec85815_5526_1_1360 Bool.false (nat_lit 65535) (ec85815_5526_1_2626 P C f i)

omit hf hc in
theorem ec85815_5526_1_2647 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_691 P) (ec85815_5526_1_78 P))) (Nat.add ec85815_5526_1_918 ec85815_5526_1_818) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2236 P C f i (ec85815_5526_1_2356 P C f i)

omit hf hc in
theorem ec85815_5526_1_2648 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (ec85815_5526_1_557 P C i) ec85815_5526_1_1227 → @LT.lt.{0} Real Real.instLT (ec85815_5526_1_937 P C) (ec85815_5526_1_557 P C i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1204 ec85815_5526_1_1227) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2037 P C i (ec85815_5526_1_937 P C) (ec85815_5526_1_557 P C i) ec85815_5526_1_1204 ec85815_5526_1_1227 (ec85815_5526_1_2629 P C i)

omit hf hc in
theorem ec85815_5526_1_2649 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_552 (ec85815_5526_1_1812 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_552 (ec85815_5526_1_78 P) (ec85815_5526_1_1812 P C) (ec85815_5526_1_2630 P C i)

omit hf hc in
theorem ec85815_5526_1_2657 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) ec85815_5526_1_1387 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1389 ec85815_5526_1_1387) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1984 P C f i ec85815_5526_1_1389 ec85815_5526_1_1387 Bool.false Bool.false (ec85815_5526_1_2637 P C f i)

omit hf hc in
theorem ec85815_5526_1_2666 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (ec85815_5526_1_783 P) ec85815_5526_1_904 → @Eq.{1} Real (ec85815_5526_1_783 P) (ec85815_5526_1_733 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1304 ec85815_5526_1_904) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1986 P C f i (ec85815_5526_1_733 P) (ec85815_5526_1_783 P) ec85815_5526_1_1304 ec85815_5526_1_904 (ec85815_5526_1_2647 P C f i)

omit hf hc in
theorem ec85815_5526_1_2671 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_524 (ec85815_5526_1_1789 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_524 (ec85815_5526_1_686 P) (ec85815_5526_1_1789 P C) (ec85815_5526_1_2649 P C i)

omit hf hc in
theorem ec85815_5526_1_2696 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_502 (ec85815_5526_1_1736 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_502 (ec85815_5526_1_781 P) (ec85815_5526_1_1736 P C) (ec85815_5526_1_2671 P C i)

omit hf hc in
theorem ec85815_5526_1_2697 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (ec85815_5526_1_781 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 ec85815_5526_1_502) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i ec85815_5526_1_502 (ec85815_5526_1_781 P) (ec85815_5526_1_1736 P C) (ec85815_5526_1_2671 P C i)

omit hf hc in
theorem ec85815_5526_1_2700 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5526_1_108 P) (ec85815_5526_1_9 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_873 ec85815_5526_1_843) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2350 P C f i (ec85815_5526_1_2326 P C f i)

omit hf hc in
theorem ec85815_5526_1_2701 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_873 ec85815_5526_1_843) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2700 P C f i (ec85815_5526_1_40 P)

omit hf hc in
theorem ec85815_5526_1_2703 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5526_1_937 P C) (ec85815_5526_1_895 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1419 ec85815_5526_1_885) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2416 P C f i (ec85815_5526_1_2265 P C f i)

omit hf hc in
theorem ec85815_5526_1_2704 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1419 ec85815_5526_1_885) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2703 P C f i (ec85815_5526_1_1762 P C)

omit hf hc in
theorem ec85815_5526_1_2712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.mul (Nat.succ (nat_lit 632422399)) ec85815_5526_1_1290) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1985 P C f i ec85815_5526_1_1290 Bool.false (nat_lit 632422399) (ec85815_5526_1_2701 P C f i)

omit hf hc in
theorem ec85815_5526_1_2717 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5526_1_1575) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1985 P C f i ec85815_5526_1_1575 Bool.false (nat_lit 65535) (ec85815_5526_1_2704 P C f i)

omit hf hc in
theorem ec85815_5526_1_2719 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_462 (ec85815_5526_1_1706 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_462 (ec85815_5526_1_189 P C) (ec85815_5526_1_1706 P C) (ec85815_5526_1_2696 P C i)

omit hf hc in
theorem ec85815_5526_1_2729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) ec85815_5526_1_1406 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1303 ec85815_5526_1_1406) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1984 P C f i ec85815_5526_1_1303 ec85815_5526_1_1406 Bool.false Bool.false (ec85815_5526_1_2712 P C f i)

omit hf hc in
theorem ec85815_5526_1_2740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) ec85815_5526_1_1715 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1584 ec85815_5526_1_1715) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1984 P C f i ec85815_5526_1_1584 ec85815_5526_1_1715 Bool.false Bool.true (ec85815_5526_1_2717 P C f i)

omit hf hc in
theorem ec85815_5526_1_2745 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_443 (ec85815_5526_1_1608 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_443 (ec85815_5526_1_683 P) (ec85815_5526_1_1608 P C) (ec85815_5526_1_2719 P C i)

omit hf hc in
theorem ec85815_5526_1_2765 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) (ec85815_5526_1_845 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 ec85815_5526_1_392) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2028 P C i ec85815_5526_1_392 (ec85815_5526_1_845 P C) (ec85815_5526_1_1441 P) (ec85815_5526_1_2745 P C i)

omit hf hc in
theorem ec85815_5526_1_2898 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5526_1_783 P) (ec85815_5526_1_733 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1304 ec85815_5526_1_904) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2666 P C f i (ec85815_5526_1_2240 P C f i)

omit hf hc in
theorem ec85815_5526_1_2901 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1304 ec85815_5526_1_904) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2898 P C f i (ec85815_5526_1_1586 P)

omit hf hc in
theorem ec85815_5526_1_2911 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5526_1_1529) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1985 P C f i ec85815_5526_1_1529 Bool.false (nat_lit 65535) (ec85815_5526_1_2901 P C f i)

omit hf hc in
theorem ec85815_5526_1_2927 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) ec85815_5526_1_1378 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1538 ec85815_5526_1_1378) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1984 P C f i ec85815_5526_1_1538 ec85815_5526_1_1378 Bool.false Bool.false (ec85815_5526_1_2911 P C f i)

omit hf hc in
theorem ec85815_5526_1_3015 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT (ec85815_5526_1_937 P C) (ec85815_5526_1_557 P C i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1204 ec85815_5526_1_1227) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2648 P C i (ec85815_5526_1_2575 P C i)

omit hf hc in
theorem ec85815_5526_1_3016 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1389 ec85815_5526_1_1387) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2657 P C f i (ec85815_5526_1_2580 P C f i)

omit hf hc in
theorem ec85815_5526_1_3017 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE (ec85815_5526_1_291 P i) (ec85815_5526_1_781 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1243 ec85815_5526_1_1157) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2534 P C i (ec85815_5526_1_2697 P C i)

omit hf hc in
theorem ec85815_5526_1_3042 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1303 ec85815_5526_1_1406) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2729 P C f i (ec85815_5526_1_2553 P C f i)

omit hf hc in
theorem ec85815_5526_1_3051 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) ec85815_5526_1_1685 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1671 ec85815_5526_1_1685) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1984 P C f i ec85815_5526_1_1671 ec85815_5526_1_1685 Bool.false Bool.false (ec85815_5526_1_3042 P C f i)

omit hf hc in
theorem ec85815_5526_1_3060 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE (ec85815_5526_1_290 P C) (ec85815_5526_1_845 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2030 P C i) (Nat.add ec85815_5526_1_1236 ec85815_5526_1_1128) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2566 P C i (ec85815_5526_1_2765 P C i)

omit hf hc in
theorem ec85815_5526_1_3106 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1538 ec85815_5526_1_1378) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2927 P C f i (ec85815_5526_1_2573 P C f i)

omit hf hc in
theorem ec85815_5526_1_3111 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) ec85815_5526_1_1831 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1742 ec85815_5526_1_1831) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1984 P C f i ec85815_5526_1_1742 ec85815_5526_1_1831 Bool.false Bool.true (ec85815_5526_1_3106 P C f i)

omit hf hc in
theorem ec85815_5526_1_3285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1671 ec85815_5526_1_1685) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3051 P C f i (ec85815_5526_1_3016 P C f i)

omit hf hc in
theorem ec85815_5526_1_3288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) ec85815_5526_1_1900 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1838 ec85815_5526_1_1900) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1984 P C f i ec85815_5526_1_1838 ec85815_5526_1_1900 Bool.false Bool.true (ec85815_5526_1_3285 P C f i)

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

@[reducible] noncomputable def ec82752_1634_1_372 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_350

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end


