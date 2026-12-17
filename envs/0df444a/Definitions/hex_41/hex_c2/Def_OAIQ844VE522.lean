-- Prove2me | Definitions.hex_41.hex_c2.Def_OAIQ844VE522
-- name    : OAIQ844VE522
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T04:52:05.550517+00:00
-- url     : https://prove2.me/theorems/41c2bdef-d6fe-59c7-8b7b-14cbcb6a9f9e
-- title:
--   Definitions bundle OAIQ844VE522 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 72 declarations of OpenAI's Lean: 1 definition and 71 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_380`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE517` and `OAIQ844VE518` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE532`, `OAIQ844VE533` and `OAIQ844VE534`.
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
import Definitions.hex_6b.hex_d2.Def_OAIQ844VE517
import Definitions.hex_e8.hex_f2.Def_OAIQ844VE518

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
@[reducible] noncomputable def ec85815_5526_1_380 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 269103999)) ec85815_5526_1_228

omit hf hc in
theorem ec85815_5526_1_2104 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) ec85815_5526_1_740 (ec85815_5526_1_1943 P C f i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1962 P C f i ec85815_5526_1_740 (ec85815_5526_1_515 f) (ec85815_5526_1_1943 P C f i) (ec85815_5526_1_1963 P C f i)

omit hf hc in
theorem ec85815_5526_1_2106 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i) ec85815_5526_1_680 (ec85815_5526_1_1947 P C f i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1982 P C f i ec85815_5526_1_680 (ec85815_5526_1_684 P) (ec85815_5526_1_1947 P C f i) (ec85815_5526_1_1981 P C f i)

omit hf hc in
theorem ec85815_5526_1_2112 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) ec85815_5526_1_718 (ec85815_5526_1_1920 P C f i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1962 P C f i ec85815_5526_1_718 (ec85815_5526_1_636 P C f i) (ec85815_5526_1_1920 P C f i) (ec85815_5526_1_2104 P C f i)

omit hf hc in
theorem ec85815_5526_1_2113 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i) ec85815_5526_1_643 (ec85815_5526_1_1942 P C f i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1982 P C f i ec85815_5526_1_643 (ec85815_5526_1_189 P C) (ec85815_5526_1_1942 P C f i) (ec85815_5526_1_2106 P C f i)

omit hf hc in
theorem ec85815_5526_1_2116 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) ec85815_5526_1_696 (ec85815_5526_1_1908 P C f i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1962 P C f i ec85815_5526_1_696 (ec85815_5526_1_684 P) (ec85815_5526_1_1908 P C f i) (ec85815_5526_1_2112 P C f i)

omit hf hc in
theorem ec85815_5526_1_2119 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i) ec85815_5526_1_614 (ec85815_5526_1_1922 P C f i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1982 P C f i ec85815_5526_1_614 (ec85815_5526_1_606 P) (ec85815_5526_1_1922 P C f i) (ec85815_5526_1_2113 P C f i)

omit hf hc in
theorem ec85815_5526_1_2122 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) ec85815_5526_1_672 (ec85815_5526_1_1896 P C f i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1962 P C f i ec85815_5526_1_672 (ec85815_5526_1_705 P) (ec85815_5526_1_1896 P C f i) (ec85815_5526_1_2116 P C f i)

omit hf hc in
theorem ec85815_5526_1_2124 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i) ec85815_5526_1_596 (ec85815_5526_1_1911 P C f i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1982 P C f i ec85815_5526_1_596 (ec85815_5526_1_635 P) (ec85815_5526_1_1911 P C f i) (ec85815_5526_1_2119 P C f i)

omit hf hc in
theorem ec85815_5526_1_2127 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) ec85815_5526_1_649 (ec85815_5526_1_1885 P C f i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1962 P C f i ec85815_5526_1_649 (ec85815_5526_1_189 P C) (ec85815_5526_1_1885 P C f i) (ec85815_5526_1_2122 P C f i)

omit hf hc in
theorem ec85815_5526_1_2133 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i) ec85815_5526_1_575 (ec85815_5526_1_1870 P C f i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1982 P C f i ec85815_5526_1_575 (ec85815_5526_1_1583 P C) (ec85815_5526_1_1870 P C f i) (ec85815_5526_1_2124 P C f i)

omit hf hc in
theorem ec85815_5526_1_2134 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (ec85815_5526_1_1583 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_704 ec85815_5526_1_575) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1979 P C f i ec85815_5526_1_575 (ec85815_5526_1_1583 P C) (ec85815_5526_1_1870 P C f i) (ec85815_5526_1_2124 P C f i)

omit hf hc in
theorem ec85815_5526_1_2155 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) ec85815_5526_1_613 (ec85815_5526_1_1871 P C f i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1962 P C f i ec85815_5526_1_613 (ec85815_5526_1_788 P) (ec85815_5526_1_1871 P C f i) (ec85815_5526_1_2127 P C f i)

omit hf hc in
theorem ec85815_5526_1_2162 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_611 P C f i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_704 ec85815_5526_1_547) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1983 P C f i ec85815_5526_1_547 (ec85815_5526_1_611 P C f i) (ec85815_5526_1_1857 P C) (ec85815_5526_1_2133 P C f i)

omit hf hc in
theorem ec85815_5526_1_2163 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i) ec85815_5526_1_547 (ec85815_5526_1_1857 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1982 P C f i ec85815_5526_1_547 (ec85815_5526_1_611 P C f i) (ec85815_5526_1_1857 P C) (ec85815_5526_1_2133 P C f i)

omit hf hc in
theorem ec85815_5526_1_2164 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (ec85815_5526_1_611 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_704 ec85815_5526_1_547) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1979 P C f i ec85815_5526_1_547 (ec85815_5526_1_611 P C f i) (ec85815_5526_1_1857 P C) (ec85815_5526_1_2133 P C f i)

omit hf hc in
theorem ec85815_5526_1_2180 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) ec85815_5526_1_597 (ec85815_5526_1_1846 P C f i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1962 P C f i ec85815_5526_1_597 (ec85815_5526_1_935 P C) (ec85815_5526_1_1846 P C f i) (ec85815_5526_1_2155 P C f i)

omit hf hc in
theorem ec85815_5526_1_2183 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (ec85815_5526_1_1583 P C) ec85815_5526_1_1031 → @LT.lt.{0} Real Real.instLT (ec85815_5526_1_611 P C f i) (ec85815_5526_1_1583 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1016 ec85815_5526_1_1031) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1987 P C f i (ec85815_5526_1_611 P C f i) (ec85815_5526_1_1583 P C) ec85815_5526_1_1016 ec85815_5526_1_1031 (ec85815_5526_1_2162 P C f i)

omit hf hc in
theorem ec85815_5526_1_2184 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i) ec85815_5526_1_523 (ec85815_5526_1_1841 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1982 P C f i ec85815_5526_1_523 (ec85815_5526_1_633 P) (ec85815_5526_1_1841 P C) (ec85815_5526_1_2163 P C f i)

omit hf hc in
theorem ec85815_5526_1_2205 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) ec85815_5526_1_571 (ec85815_5526_1_1827 P C f i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1962 P C f i ec85815_5526_1_571 (ec85815_5526_1_633 P) (ec85815_5526_1_1827 P C f i) (ec85815_5526_1_2180 P C f i)

omit hf hc in
theorem ec85815_5526_1_2220 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i) ec85815_5526_1_503 (ec85815_5526_1_1816 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1982 P C f i ec85815_5526_1_503 (ec85815_5526_1_691 P) (ec85815_5526_1_1816 P C) (ec85815_5526_1_2184 P C f i)

omit hf hc in
theorem ec85815_5526_1_2222 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_5526_1_914 P C))) (Nat.mul (nat_lit 4) ec85815_5526_1_761) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (Nat.add (Nat.add ec85815_5526_1_1940 ec85815_5526_1_2005) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec85815_5526_1_761) (ec85815_5526_1_713 ec85815_5526_1_547))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (Nat.add ec85815_5526_1_1940 ec85815_5526_1_2005) s → @LE.le.{0} Real Real.instLE (ec85815_5526_1_611 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_5526_1_914 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i) (Nat.add ec85815_5526_1_1940 ec85815_5526_1_2005) (ec85815_5526_1_611 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_5526_1_914 P C)) (ec85815_5526_1_713 ec85815_5526_1_547) (Nat.mul (nat_lit 4) ec85815_5526_1_761) (ec85815_5526_1_2164 P C f i)

omit hf hc in
theorem ec85815_5526_1_2228 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) ec85815_5526_1_548 (ec85815_5526_1_1800 P C f i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1962 P C f i ec85815_5526_1_548 (ec85815_5526_1_691 P) (ec85815_5526_1_1800 P C f i) (ec85815_5526_1_2205 P C f i)

omit hf hc in
theorem ec85815_5526_1_2239 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i) ec85815_5526_1_469 (ec85815_5526_1_1791 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1982 P C f i ec85815_5526_1_469 (ec85815_5526_1_783 P) (ec85815_5526_1_1791 P C) (ec85815_5526_1_2220 P C f i)

omit hf hc in
theorem ec85815_5526_1_2242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5526_1_635 P) (ec85815_5526_1_606 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1088 ec85815_5526_1_1061) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1986 P C f i (ec85815_5526_1_606 P) (ec85815_5526_1_635 P) ec85815_5526_1_1088 ec85815_5526_1_1061 (ec85815_5526_1_1983 P C f i ec85815_5526_1_614 (ec85815_5526_1_606 P) (ec85815_5526_1_1922 P C f i) (ec85815_5526_1_2113 P C f i)) (ec85815_5526_1_1979 P C f i ec85815_5526_1_596 (ec85815_5526_1_635 P) (ec85815_5526_1_1911 P C f i) (ec85815_5526_1_2119 P C f i))

omit hf hc in
theorem ec85815_5526_1_2243 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1088 ec85815_5526_1_1061) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2242 P C f i (ec85815_5526_1_628 P)

omit hf hc in
theorem ec85815_5526_1_2259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) ec85815_5526_1_520 (ec85815_5526_1_1766 P C f i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1962 P C f i ec85815_5526_1_520 (ec85815_5526_1_638 P) (ec85815_5526_1_1766 P C f i) (ec85815_5526_1_2228 P C f i)

omit hf hc in
theorem ec85815_5526_1_2267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i) ec85815_5526_1_458 (ec85815_5526_1_1725 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1982 P C f i ec85815_5526_1_458 (ec85815_5526_1_937 P C) (ec85815_5526_1_1725 P C) (ec85815_5526_1_2239 P C f i)

omit hf hc in
theorem ec85815_5526_1_2269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5526_1_1458) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1985 P C f i ec85815_5526_1_1458 Bool.false (nat_lit 65535) (ec85815_5526_1_2243 P C f i)

omit hf hc in
theorem ec85815_5526_1_2284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) ec85815_5526_1_497 (ec85815_5526_1_1703 P C f i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1962 P C f i ec85815_5526_1_497 (ec85815_5526_1_783 P) (ec85815_5526_1_1703 P C f i) (ec85815_5526_1_2259 P C f i)

omit hf hc in
theorem ec85815_5526_1_2290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i) ec85815_5526_1_386 (ec85815_5526_1_1708 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1982 P C f i ec85815_5526_1_386 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5526_1_1708 P C) (ec85815_5526_1_2267 P C f i)

omit hf hc in
theorem ec85815_5526_1_2309 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) ec85815_5526_1_466 (ec85815_5526_1_1550 P C f i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1962 P C f i ec85815_5526_1_466 (ec85815_5526_1_937 P C) (ec85815_5526_1_1550 P C f i) (ec85815_5526_1_2284 P C f i)

omit hf hc in
theorem ec85815_5526_1_2311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i)) (ec85815_5526_1_937 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_772 ec85815_5526_1_466) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1960 P C f i ec85815_5526_1_466 (ec85815_5526_1_937 P C) (ec85815_5526_1_1550 P C f i) (ec85815_5526_1_2284 P C f i)

omit hf hc in
theorem ec85815_5526_1_2325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i) ec85815_5526_1_329 (ec85815_5526_1_1684 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1982 P C f i ec85815_5526_1_329 (ec85815_5526_1_108 P) (ec85815_5526_1_1684 P C) (ec85815_5526_1_2290 P C f i)

omit hf hc in
theorem ec85815_5526_1_2335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) ec85815_5526_1_459 (ec85815_5526_1_1511 P C f i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1962 P C f i ec85815_5526_1_459 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5526_1_1511 P C f i) (ec85815_5526_1_2309 P C f i)

omit hf hc in
theorem ec85815_5526_1_2338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) ec85815_5526_1_538 ec85815_5526_1_871 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_937 P C) ec85815_5526_1_538) (Nat.add ec85815_5526_1_1009 ec85815_5526_1_871) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1964 P C f i (ec85815_5526_1_937 P C) ec85815_5526_1_538 ec85815_5526_1_1009 ec85815_5526_1_871 (ec85815_5526_1_2311 P C f i)

omit hf hc in
theorem ec85815_5526_1_2357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i) ec85815_5526_1_238 (ec85815_5526_1_1652 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1982 P C f i ec85815_5526_1_238 (ec85815_5526_1_78 P) (ec85815_5526_1_1652 P C) (ec85815_5526_1_2325 P C f i)

omit hf hc in
theorem ec85815_5526_1_2377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) ec85815_5526_1_416 (ec85815_5526_1_1443 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1962 P C f i ec85815_5526_1_416 (ec85815_5526_1_50 f) (ec85815_5526_1_1443 P C i) (ec85815_5526_1_2335 P C f i)

omit hf hc in
theorem ec85815_5526_1_2392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i) ec85815_5526_1_161 (ec85815_5526_1_1222 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1982 P C f i ec85815_5526_1_161 (ec85815_5526_1_1399 P C) (ec85815_5526_1_1222 P C) (ec85815_5526_1_2357 P C f i)

omit hf hc in
theorem ec85815_5526_1_2404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) ec85815_5526_1_318 (ec85815_5526_1_1357 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1962 P C f i ec85815_5526_1_318 (ec85815_5526_1_108 P) (ec85815_5526_1_1357 P C i) (ec85815_5526_1_2377 P C f i)

omit hf hc in
theorem ec85815_5526_1_2415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT (ec85815_5526_1_611 P C f i) (ec85815_5526_1_1583 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1016 ec85815_5526_1_1031) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2183 P C f i (ec85815_5526_1_2134 P C f i)

omit hf hc in
theorem ec85815_5526_1_2417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i) ec85815_5526_1_100 ec85815_5526_1_556 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1982 P C f i ec85815_5526_1_100 (ec85815_5526_1_914 P C) ec85815_5526_1_556 (ec85815_5526_1_2392 P C f i)

omit hf hc in
theorem ec85815_5526_1_2418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_914 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_704 ec85815_5526_1_100) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1983 P C f i ec85815_5526_1_100 (ec85815_5526_1_914 P C) ec85815_5526_1_556 (ec85815_5526_1_2392 P C f i)

omit hf hc in
theorem ec85815_5526_1_2428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) ec85815_5526_1_274 (ec85815_5526_1_1277 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1962 P C f i ec85815_5526_1_274 (ec85815_5526_1_78 P) (ec85815_5526_1_1277 P C i) (ec85815_5526_1_2404 P C f i)

omit hf hc in
theorem ec85815_5526_1_2444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) ec85815_5526_1_204 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_704 ec85815_5526_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1979 P C f i ec85815_5526_1_42 ec85815_5526_1_204 ec85815_5526_1_317 (ec85815_5526_1_2417 P C f i)

omit hf hc in
theorem ec85815_5526_1_2445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_5526_1_914 P C))) (Nat.mul (nat_lit 4) ec85815_5526_1_761) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1991 P C f i (ec85815_5526_1_914 P C) ec85815_5526_1_761 (nat_lit 4) (ec85815_5526_1_2418 P C f i)

omit hf hc in
theorem ec85815_5526_1_2450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) ec85815_5526_1_162 (ec85815_5526_1_875 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1962 P C f i ec85815_5526_1_162 (ec85815_5526_1_681 P) (ec85815_5526_1_875 P C i) (ec85815_5526_1_2428 P C f i)

omit hf hc in
theorem ec85815_5526_1_2471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i)) ec85815_5526_1_519 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_772 ec85815_5526_1_98) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1960 P C f i ec85815_5526_1_98 ec85815_5526_1_519 (ec85815_5526_1_531 P C i) (ec85815_5526_1_2450 P C f i)

omit hf hc in
theorem ec85815_5526_1_2472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) ec85815_5526_1_98 (ec85815_5526_1_531 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1962 P C f i ec85815_5526_1_98 ec85815_5526_1_519 (ec85815_5526_1_531 P C i) (ec85815_5526_1_2450 P C f i)

omit hf hc in
theorem ec85815_5526_1_2490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i) ec85815_5526_1_13 (ec85815_5526_1_362 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1962 P C f i ec85815_5526_1_13 ec85815_5526_1_134 (ec85815_5526_1_362 P C i) (ec85815_5526_1_2472 P C f i)

omit hf hc in
theorem ec85815_5526_1_2494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec85815_5526_1_519) (Nat.mul (nat_lit 2) ec85815_5526_1_841) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1972 P C f i ec85815_5526_1_519 ec85815_5526_1_841 (nat_lit 2) (ec85815_5526_1_2471 P C f i)

omit hf hc in
theorem ec85815_5526_1_2511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_127 P C i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_772 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1961 P C f i (nat_lit 1) (ec85815_5526_1_127 P C i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2383319334323274069017800)) (ec85815_5526_1_2490 P C f i)

omit hf hc in
theorem ec85815_5526_1_2579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_515 f) (ec85815_5526_1_127 P C i))) (Nat.add ec85815_5526_1_1203 ec85815_5526_1_799) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1974 P C f i (ec85815_5526_1_515 f) (ec85815_5526_1_127 P C i) ec85815_5526_1_1203 ec85815_5526_1_799 (ec85815_5526_1_1961 P C f i ec85815_5526_1_740 (ec85815_5526_1_515 f) (ec85815_5526_1_1943 P C f i) (ec85815_5526_1_1963 P C f i)) (ec85815_5526_1_2511 P C f i)

omit hf hc in
theorem ec85815_5526_1_2601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) (ec85815_5526_1_636 P C f i) ec85815_5526_1_1198 → @Eq.{1} Real (ec85815_5526_1_636 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_515 f) (ec85815_5526_1_127 P C i)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add ec85815_5526_1_1433 ec85815_5526_1_1198) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1969 P C f i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_515 f) (ec85815_5526_1_127 P C i)) (ec85815_5526_1_636 P C f i) ec85815_5526_1_1433 ec85815_5526_1_1198 (ec85815_5526_1_2579 P C f i)

omit hf hc in
theorem ec85815_5526_1_2658 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5526_1_636 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_515 f) (ec85815_5526_1_127 P C i)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add ec85815_5526_1_1433 ec85815_5526_1_1198) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2601 P C f i (ec85815_5526_1_1960 P C f i ec85815_5526_1_718 (ec85815_5526_1_636 P C f i) (ec85815_5526_1_1920 P C f i) (ec85815_5526_1_2104 P C f i))

omit hf hc in
theorem ec85815_5526_1_2665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add ec85815_5526_1_1433 ec85815_5526_1_1198) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2658 P C f i ((ec85815_5526_1_563 P C f i).2.2.2.2.2.2.2.2.2.2.1 (ec85815_5526_1_1852 P C f hf i))

omit hf hc in
theorem ec85815_5526_1_2675 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.mul (Nat.succ (nat_lit 49)) ec85815_5526_1_1642) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1970 P C f i ec85815_5526_1_1642 Bool.false (nat_lit 49) (ec85815_5526_1_2665 P C f hf i)

omit hf hc in
theorem ec85815_5526_1_2679 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (Nat.add (Nat.add ec85815_5526_1_1940 ec85815_5526_1_2005) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec85815_5526_1_761) (ec85815_5526_1_713 ec85815_5526_1_547))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (Nat.add ec85815_5526_1_1940 ec85815_5526_1_2005) s → @LE.le.{0} Real Real.instLE (ec85815_5526_1_611 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_5526_1_914 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2222 P C f i (ec85815_5526_1_2445 P C f i)

omit hf hc in
theorem ec85815_5526_1_2680 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (Nat.add (Nat.add ec85815_5526_1_1940 ec85815_5526_1_2005) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 4) ec85815_5526_1_761) (ec85815_5526_1_713 ec85815_5526_1_547))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (Nat.add ec85815_5526_1_1940 ec85815_5526_1_2005) s → @LE.le.{0} Real Real.instLE (ec85815_5526_1_611 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_5526_1_914 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2679 P C f i (nat_lit 0)

omit hf hc in
theorem ec85815_5526_1_2681 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (Nat.add ec85815_5526_1_1940 ec85815_5526_1_2005) s → @LE.le.{0} Real Real.instLE (ec85815_5526_1_611 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_5526_1_914 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2680 P C f i (@Eq.refl.{1} Bool Bool.true)

omit hf hc in
theorem ec85815_5526_1_2682 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)) (Nat.add ec85815_5526_1_1940 ec85815_5526_1_2005) Bool.true → @LE.le.{0} Real Real.instLE (ec85815_5526_1_611 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_5526_1_914 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2681 P C f i Bool.true

omit hf hc in
theorem ec85815_5526_1_2702 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) ec85815_5526_1_1783 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add ec85815_5526_1_1650 ec85815_5526_1_1783) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1966 P C f i ec85815_5526_1_1650 ec85815_5526_1_1783 Bool.false Bool.true (ec85815_5526_1_2675 P C f hf i)

omit hf hc in
theorem ec85815_5526_1_2796 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_937 P C) ec85815_5526_1_538) (Nat.add ec85815_5526_1_1009 ec85815_5526_1_871) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2338 P C f i (ec85815_5526_1_2494 P C f i)

omit hf hc in
theorem ec85815_5526_1_2881 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE (ec85815_5526_1_636 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_937 P C) ec85815_5526_1_538) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add ec85815_5526_1_1189 ec85815_5526_1_1374) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1968 P C f i (ec85815_5526_1_636 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_937 P C) ec85815_5526_1_538) ec85815_5526_1_1189 ec85815_5526_1_1374 (ec85815_5526_1_1961 P C f i ec85815_5526_1_718 (ec85815_5526_1_636 P C f i) (ec85815_5526_1_1920 P C f i) (ec85815_5526_1_2104 P C f i)) (ec85815_5526_1_2796 P C f i)

omit hf hc in
theorem ec85815_6426_1_190 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ratio P) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_133 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ratio P) (ec85815_6426_1_133 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ratio P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_133 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ratio P) (ec85815_6426_1_133 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ratio P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_133 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ratio P) (ec85815_6426_1_133 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ratio P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ratio P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ratio P) (ec85815_6426_1_133 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_133 P C) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_133 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ratio P) (ec85815_6426_1_133 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ratio P) (ec85815_6426_1_133 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ratio P) (ec85815_6426_1_133 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ratio P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_133 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ratio P) (ec85815_6426_1_133 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ratio P) (ec85815_6426_1_133 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ratio P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_133 P C))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ratio P) (ec85815_6426_1_133 P C)).2.2.2.2.2

omit hf hc in
theorem ec85815_6426_1_268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (ν : Nat), And (@LE.le.{0} Real Real.instLE (ec85815_6426_1_203 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_98 ν) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_203 P C) (ec85815_6426_1_98 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_6426_1_203 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_98 ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_203 P C) (ec85815_6426_1_98 ν))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_203 P C) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_203 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_203 P C) (ec85815_6426_1_98 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_98 ν) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_98 ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_203 P C) (ec85815_6426_1_98 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_203 P C) (ec85815_6426_1_98 ν)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_203 P C) (ec85815_6426_1_98 ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_203 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_98 ν)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_203 P C) (ec85815_6426_1_98 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_203 P C) (ec85815_6426_1_98 ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_203 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_98 ν)))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (ν : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_6426_1_203 P C) (ec85815_6426_1_98 ν)).2.2.2.2.2.2

omit hf hc in
theorem ec85815_6426_1_279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_6426_1_276 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_6426_1_276 P))) (ec85815_6426_1_276 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_6426_1_276 P)

omit hf hc in
theorem ec85815_6426_1_310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_278 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_93 P C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_278 P) (ec85815_6426_1_93 P C))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_278 P) → @LT.lt.{0} Real Real.instLT (ec85815_6426_1_93 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_278 P) (ec85815_6426_1_93 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_6426_1_278 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_93 P C) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_278 P) (ec85815_6426_1_93 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_6426_1_278 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec85815_6426_1_93 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_278 P) (ec85815_6426_1_93 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_278 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_93 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_278 P) (ec85815_6426_1_93 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_278 P) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_93 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_278 P) (ec85815_6426_1_93 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_6426_1_278 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_93 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_278 P) (ec85815_6426_1_93 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_6426_1_278 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_93 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_278 P) (ec85815_6426_1_93 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_278 P) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_278 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_278 P) (ec85815_6426_1_93 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_93 P C) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_93 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_278 P) (ec85815_6426_1_93 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_278 P) (ec85815_6426_1_93 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_278 P) (ec85815_6426_1_93 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_278 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_93 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_278 P) (ec85815_6426_1_93 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_278 P) (ec85815_6426_1_93 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_278 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_93 P C)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_6426_1_278 P) (ec85815_6426_1_93 P C)

omit hf hc in
theorem ec85815_6426_1_337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_6426_1_329 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_329 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec85815_6426_1_329 P)

omit hf hc in
theorem ec85815_6426_1_448 :
    ∀ (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_445 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_6426_1_445 f)

omit hf hc in
theorem ec85815_6426_1_455 :
    ∀ (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_445 f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_6426_1_445 f)

omit hf hc in
theorem ec85815_6426_1_541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_228 P) → @LT.lt.{0} Real Real.instLT (ec85815_6426_1_491 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_228 P) (ec85815_6426_1_491 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_6426_1_228 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_491 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_228 P) (ec85815_6426_1_491 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_6426_1_228 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec85815_6426_1_491 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_228 P) (ec85815_6426_1_491 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_228 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_491 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_228 P) (ec85815_6426_1_491 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_228 P) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_491 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_228 P) (ec85815_6426_1_491 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_6426_1_228 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_491 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_228 P) (ec85815_6426_1_491 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_6426_1_228 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_491 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_228 P) (ec85815_6426_1_491 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_228 P) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_228 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_228 P) (ec85815_6426_1_491 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_491 P) → @LE.le.{0} Real Real.instLE (ec85815_6426_1_491 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_228 P) (ec85815_6426_1_491 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_228 P) (ec85815_6426_1_491 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_228 P) (ec85815_6426_1_491 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_228 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_491 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_228 P) (ec85815_6426_1_491 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_6426_1_228 P) (ec85815_6426_1_491 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_228 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_491 P))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_6426_1_228 P) (ec85815_6426_1_491 P)).2

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


