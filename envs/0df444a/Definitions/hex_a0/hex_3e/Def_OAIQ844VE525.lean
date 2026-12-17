-- Prove2me | Definitions.hex_a0.hex_3e.Def_OAIQ844VE525
-- name    : OAIQ844VE525
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T04:40:48.799512+00:00
-- url     : https://prove2.me/theorems/a03ee61d-bca0-5fa5-be30-467126b5af8a
-- title:
--   Definitions bundle OAIQ844VE525 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 151 declarations of OpenAI's Lean: 3 definitions and 148 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1271`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1295`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE517` and `OAIQ844VE519` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE535` and `OAIQ844VE536`.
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
import Definitions.hex_a1.hex_15.Def_OAIQ844VE519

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
@[reducible] noncomputable def ec85815_5526_1_1143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_1139

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1271 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_518

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1295 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_587

omit hf hc in
theorem ec85815_5526_1_2101 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) ec85815_5526_1_734 (ec85815_5526_1_1913 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1925 P ec85815_5526_1_734 ec85815_5526_1_65 (ec85815_5526_1_1913 P) (ec85815_5526_1_1927 P)

omit hf hc in
theorem ec85815_5526_1_2108 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) ec85815_5526_1_726 (ec85815_5526_1_1905 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1925 P ec85815_5526_1_726 (ec85815_5526_1_152 P) (ec85815_5526_1_1905 P) (ec85815_5526_1_2101 P)

omit hf hc in
theorem ec85815_5526_1_2114 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) ec85815_5526_1_699 (ec85815_5526_1_1892 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1925 P ec85815_5526_1_699 ec85815_5526_1_594 (ec85815_5526_1_1892 P) (ec85815_5526_1_2108 P)

omit hf hc in
theorem ec85815_5526_1_2121 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) ec85815_5526_1_674 (ec85815_5526_1_1880 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1925 P ec85815_5526_1_674 (ec85815_5526_1_647 P) (ec85815_5526_1_1880 P) (ec85815_5526_1_2114 P)

omit hf hc in
theorem ec85815_5526_1_2123 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) ec85815_5526_1_651 (ec85815_5526_1_1869 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1925 P ec85815_5526_1_651 (ec85815_5526_1_78 P) (ec85815_5526_1_1869 P) (ec85815_5526_1_2121 P)

omit hf hc in
theorem ec85815_5526_1_2128 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_685 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_762 ec85815_5526_1_622) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1926 P ec85815_5526_1_622 (ec85815_5526_1_685 P) (ec85815_5526_1_1851 P) (ec85815_5526_1_2123 P)

omit hf hc in
theorem ec85815_5526_1_2129 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (ec85815_5526_1_685 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_762 ec85815_5526_1_622) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1924 P ec85815_5526_1_622 (ec85815_5526_1_685 P) (ec85815_5526_1_1851 P) (ec85815_5526_1_2123 P)

omit hf hc in
theorem ec85815_5526_1_2130 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) ec85815_5526_1_622 (ec85815_5526_1_1851 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1925 P ec85815_5526_1_622 (ec85815_5526_1_685 P) (ec85815_5526_1_1851 P) (ec85815_5526_1_2123 P)

omit hf hc in
theorem ec85815_5526_1_2132 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.mul (Nat.succ (nat_lit 12421043453951999)) ec85815_5526_1_1541) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1929 P ec85815_5526_1_1541 Bool.false (nat_lit 12421043453951999) (ec85815_5526_1_1931 P ec85815_5526_1_65 ec85815_5526_1_594 ec85815_5526_1_1202 ec85815_5526_1_1182 (ec85815_5526_1_1926 P ec85815_5526_1_734 ec85815_5526_1_65 (ec85815_5526_1_1913 P) (ec85815_5526_1_1927 P)) (ec85815_5526_1_1924 P ec85815_5526_1_699 ec85815_5526_1_594 (ec85815_5526_1_1892 P) (ec85815_5526_1_2108 P)) ec85815_5526_1_911)

omit hf hc in
theorem ec85815_5526_1_2143 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec85815_5526_1_594 (ec85815_5526_1_152 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1178 ec85815_5526_1_1195) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1937 P ec85815_5526_1_594 (ec85815_5526_1_152 P) ec85815_5526_1_1178 ec85815_5526_1_1195 (ec85815_5526_1_1926 P ec85815_5526_1_699 ec85815_5526_1_594 (ec85815_5526_1_1892 P) (ec85815_5526_1_2108 P)) (ec85815_5526_1_1924 P ec85815_5526_1_726 (ec85815_5526_1_152 P) (ec85815_5526_1_1905 P) (ec85815_5526_1_2101 P))

omit hf hc in
theorem ec85815_5526_1_2150 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) ec85815_5526_1_591 (ec85815_5526_1_1825 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1925 P ec85815_5526_1_591 (ec85815_5526_1_797 P) (ec85815_5526_1_1825 P) (ec85815_5526_1_2130 P)

omit hf hc in
theorem ec85815_5526_1_2151 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_797 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_762 ec85815_5526_1_591) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1926 P ec85815_5526_1_591 (ec85815_5526_1_797 P) (ec85815_5526_1_1825 P) (ec85815_5526_1_2130 P)

omit hf hc in
theorem ec85815_5526_1_2152 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (ec85815_5526_1_797 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_762 ec85815_5526_1_591) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1924 P ec85815_5526_1_591 (ec85815_5526_1_797 P) (ec85815_5526_1_1825 P) (ec85815_5526_1_2130 P)

omit hf hc in
theorem ec85815_5526_1_2169 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5526_1_797 P))) (Nat.mul (nat_lit 65536) ec85815_5526_1_1125) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1938 P (ec85815_5526_1_797 P) ec85815_5526_1_1125 (nat_lit 65536) (ec85815_5526_1_2151 P)

omit hf hc in
theorem ec85815_5526_1_2170 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_606 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_762 ec85815_5526_1_569) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1926 P ec85815_5526_1_569 (ec85815_5526_1_606 P) (ec85815_5526_1_1803 P) (ec85815_5526_1_2150 P)

omit hf hc in
theorem ec85815_5526_1_2171 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) ec85815_5526_1_569 (ec85815_5526_1_1803 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1925 P ec85815_5526_1_569 (ec85815_5526_1_606 P) (ec85815_5526_1_1803 P) (ec85815_5526_1_2150 P)

omit hf hc in
theorem ec85815_5526_1_2172 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (ec85815_5526_1_606 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_762 ec85815_5526_1_569) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1924 P ec85815_5526_1_569 (ec85815_5526_1_606 P) (ec85815_5526_1_1803 P) (ec85815_5526_1_2150 P)

omit hf hc in
theorem ec85815_5526_1_2182 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_760 P) ec85815_5526_1_220) ec85815_5526_1_1336 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5526_1_797 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_760 P) ec85815_5526_1_220) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1138 ec85815_5526_1_1336) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1932 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5526_1_797 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_760 P) ec85815_5526_1_220) ec85815_5526_1_1138 ec85815_5526_1_1336 (ec85815_5526_1_2169 P)

omit hf hc in
theorem ec85815_5526_1_2188 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (ec85815_5526_1_635 P) ec85815_5526_1_1080 → @Eq.{1} Real (ec85815_5526_1_635 P) (ec85815_5526_1_606 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1113 ec85815_5526_1_1080) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1931 P (ec85815_5526_1_606 P) (ec85815_5526_1_635 P) ec85815_5526_1_1113 ec85815_5526_1_1080 (ec85815_5526_1_2170 P)

omit hf hc in
theorem ec85815_5526_1_2190 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (ec85815_5526_1_635 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_762 ec85815_5526_1_541) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1924 P ec85815_5526_1_541 (ec85815_5526_1_635 P) (ec85815_5526_1_1763 P) (ec85815_5526_1_2171 P)

omit hf hc in
theorem ec85815_5526_1_2191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_635 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_762 ec85815_5526_1_541) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1926 P ec85815_5526_1_541 (ec85815_5526_1_635 P) (ec85815_5526_1_1763 P) (ec85815_5526_1_2171 P)

omit hf hc in
theorem ec85815_5526_1_2192 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) ec85815_5526_1_541 (ec85815_5526_1_1763 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1925 P ec85815_5526_1_541 (ec85815_5526_1_635 P) (ec85815_5526_1_1763 P) (ec85815_5526_1_2171 P)

omit hf hc in
theorem ec85815_5526_1_2215 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (ec85815_5526_1_78 P) ec85815_5526_1_1148 → @LE.le.{0} Real Real.instLE (ec85815_5526_1_635 P) (ec85815_5526_1_78 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1086 ec85815_5526_1_1148) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1937 P (ec85815_5526_1_635 P) (ec85815_5526_1_78 P) ec85815_5526_1_1086 ec85815_5526_1_1148 (ec85815_5526_1_2191 P)

omit hf hc in
theorem ec85815_5526_1_2216 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (ec85815_5526_1_103 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_762 ec85815_5526_1_521) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1924 P ec85815_5526_1_521 (ec85815_5526_1_103 P) (ec85815_5526_1_1746 P) (ec85815_5526_1_2192 P)

omit hf hc in
theorem ec85815_5526_1_2217 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) ec85815_5526_1_521 (ec85815_5526_1_1746 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1925 P ec85815_5526_1_521 (ec85815_5526_1_103 P) (ec85815_5526_1_1746 P) (ec85815_5526_1_2192 P)

omit hf hc in
theorem ec85815_5526_1_2218 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_103 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_762 ec85815_5526_1_521) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1926 P ec85815_5526_1_521 (ec85815_5526_1_103 P) (ec85815_5526_1_1746 P) (ec85815_5526_1_2192 P)

omit hf hc in
theorem ec85815_5526_1_2225 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_5526_1_103 P))) (Nat.mul (nat_lit 300) ec85815_5526_1_1056) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1938 P (ec85815_5526_1_103 P) ec85815_5526_1_1056 (nat_lit 300) (ec85815_5526_1_2218 P)

omit hf hc in
theorem ec85815_5526_1_2231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) ec85815_5526_1_498 (ec85815_5526_1_1696 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1925 P ec85815_5526_1_498 (ec85815_5526_1_529 P) (ec85815_5526_1_1696 P) (ec85815_5526_1_2217 P)

omit hf hc in
theorem ec85815_5526_1_2232 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (ec85815_5526_1_529 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_762 ec85815_5526_1_498) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1924 P ec85815_5526_1_498 (ec85815_5526_1_529 P) (ec85815_5526_1_1696 P) (ec85815_5526_1_2217 P)

omit hf hc in
theorem ec85815_5526_1_2244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (ec85815_5526_1_529 P) ec85815_5526_1_1040 → @Eq.{1} Real (ec85815_5526_1_529 P) (ec85815_5526_1_166 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1085 ec85815_5526_1_1040) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1931 P (ec85815_5526_1_166 P) (ec85815_5526_1_529 P) ec85815_5526_1_1085 ec85815_5526_1_1040 (ec85815_5526_1_2225 P)

omit hf hc in
theorem ec85815_5526_1_2251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (ec85815_5526_1_603 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_762 ec85815_5526_1_477) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1924 P ec85815_5526_1_477 (ec85815_5526_1_603 P) (ec85815_5526_1_1603 P) (ec85815_5526_1_2231 P)

omit hf hc in
theorem ec85815_5526_1_2252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) ec85815_5526_1_477 (ec85815_5526_1_1603 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1925 P ec85815_5526_1_477 (ec85815_5526_1_603 P) (ec85815_5526_1_1603 P) (ec85815_5526_1_2231 P)

omit hf hc in
theorem ec85815_5526_1_2253 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_603 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_762 ec85815_5526_1_477) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1926 P ec85815_5526_1_477 (ec85815_5526_1_603 P) (ec85815_5526_1_1603 P) (ec85815_5526_1_2231 P)

omit hf hc in
theorem ec85815_5526_1_2271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) ec85815_5526_1_960 → @Eq.{1} Real (ec85815_5526_1_603 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1006 ec85815_5526_1_960) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_5526_1_1928 P) (ec85815_5526_1_603 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) ec85815_5526_1_1006 ec85815_5526_1_960 (ec85815_5526_1_2253 P)

omit hf hc in
theorem ec85815_5526_1_2272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_760 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_762 ec85815_5526_1_444) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1926 P ec85815_5526_1_444 (ec85815_5526_1_760 P) (ec85815_5526_1_1442 P) (ec85815_5526_1_2252 P)

omit hf hc in
theorem ec85815_5526_1_2273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (ec85815_5526_1_760 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_762 ec85815_5526_1_444) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1924 P ec85815_5526_1_444 (ec85815_5526_1_760 P) (ec85815_5526_1_1442 P) (ec85815_5526_1_2252 P)

omit hf hc in
theorem ec85815_5526_1_2274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) ec85815_5526_1_444 (ec85815_5526_1_1442 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1925 P ec85815_5526_1_444 (ec85815_5526_1_760 P) (ec85815_5526_1_1442 P) (ec85815_5526_1_2252 P)

omit hf hc in
theorem ec85815_5526_1_2275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_5526_1_685 P) (ec85815_5526_1_647 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1159 ec85815_5526_1_1136) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1931 P (ec85815_5526_1_647 P) (ec85815_5526_1_685 P) ec85815_5526_1_1159 ec85815_5526_1_1136 (ec85815_5526_1_1926 P ec85815_5526_1_674 (ec85815_5526_1_647 P) (ec85815_5526_1_1880 P) (ec85815_5526_1_2114 P)) (ec85815_5526_1_2129 P)

omit hf hc in
theorem ec85815_5526_1_2276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1159 ec85815_5526_1_1136) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2275 P (ec85815_5526_1_669 P)

omit hf hc in
theorem ec85815_5526_1_2293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_762 ec85815_5526_1_400) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1924 P ec85815_5526_1_400 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5526_1_1359 P) (ec85815_5526_1_2274 P)

omit hf hc in
theorem ec85815_5526_1_2294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_762 ec85815_5526_1_400) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1926 P ec85815_5526_1_400 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5526_1_1359 P) (ec85815_5526_1_2274 P)

omit hf hc in
theorem ec85815_5526_1_2295 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) ec85815_5526_1_400 (ec85815_5526_1_1359 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1925 P ec85815_5526_1_400 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5526_1_1359 P) (ec85815_5526_1_2274 P)

omit hf hc in
theorem ec85815_5526_1_2296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) ec85815_5526_1_220 ec85815_5526_1_834 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_760 P) ec85815_5526_1_220) (Nat.add ec85815_5526_1_981 ec85815_5526_1_834) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1935 P (ec85815_5526_1_760 P) ec85815_5526_1_220 ec85815_5526_1_981 ec85815_5526_1_834 (ec85815_5526_1_2273 P)

omit hf hc in
theorem ec85815_5526_1_2297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (ec85815_5526_1_603 P) ec85815_5526_1_1018 → @LT.lt.{0} Real Real.instLT (ec85815_5526_1_760 P) (ec85815_5526_1_603 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_969 ec85815_5526_1_1018) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1932 P (ec85815_5526_1_760 P) (ec85815_5526_1_603 P) ec85815_5526_1_969 ec85815_5526_1_1018 (ec85815_5526_1_2272 P)

omit hf hc in
theorem ec85815_5526_1_2298 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5526_1_1517) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1929 P ec85815_5526_1_1517 Bool.false (nat_lit 65535) (ec85815_5526_1_2276 P)

omit hf hc in
theorem ec85815_5526_1_2313 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 100) ec85815_5526_1_926) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1946 P (nat_lit 100) (ec85815_5526_1_2293 P)

omit hf hc in
theorem ec85815_5526_1_2314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 10000) ec85815_5526_1_921) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1938 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5526_1_921 (nat_lit 10000) (ec85815_5526_1_2294 P)

omit hf hc in
theorem ec85815_5526_1_2315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 360) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 360) ec85815_5526_1_926) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1946 P (nat_lit 360) (ec85815_5526_1_2293 P)

omit hf hc in
theorem ec85815_5526_1_2316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec85815_5526_1_152 P) (ec85815_5526_1_103 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1191 ec85815_5526_1_1071) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1937 P (ec85815_5526_1_152 P) (ec85815_5526_1_103 P) ec85815_5526_1_1191 ec85815_5526_1_1071 (ec85815_5526_1_1926 P ec85815_5526_1_726 (ec85815_5526_1_152 P) (ec85815_5526_1_1905 P) (ec85815_5526_1_2101 P)) (ec85815_5526_1_2216 P)

omit hf hc in
theorem ec85815_5526_1_2317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) ec85815_5526_1_308 ec85815_5526_1_1175 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1925 P ec85815_5526_1_308 (ec85815_5526_1_511 P) ec85815_5526_1_1175 (ec85815_5526_1_2295 P)

omit hf hc in
theorem ec85815_5526_1_2319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_511 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_762 ec85815_5526_1_308) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1926 P ec85815_5526_1_308 (ec85815_5526_1_511 P) ec85815_5526_1_1175 (ec85815_5526_1_2295 P)

omit hf hc in
theorem ec85815_5526_1_2334 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_74 P))) ec85815_5526_1_950 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec85815_5526_1_1928 P) (ec85815_5526_1_74 P) ec85815_5526_1_950 (ec85815_5526_1_2315 P)

omit hf hc in
theorem ec85815_5526_1_2339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_762 ec85815_5526_1_256) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1926 P ec85815_5526_1_256 ec85815_5526_1_66 ec85815_5526_1_1039 (ec85815_5526_1_2317 P)

omit hf hc in
theorem ec85815_5526_1_2340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) ec85815_5526_1_256 ec85815_5526_1_1039 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1925 P ec85815_5526_1_256 ec85815_5526_1_66 ec85815_5526_1_1039 (ec85815_5526_1_2317 P)

omit hf hc in
theorem ec85815_5526_1_2341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) ec85815_5526_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_762 ec85815_5526_1_256) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1924 P ec85815_5526_1_256 ec85815_5526_1_66 ec85815_5526_1_1039 (ec85815_5526_1_2317 P)

omit hf hc in
theorem ec85815_5526_1_2342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (ec85815_5526_1_606 P) ec85815_5526_1_1104 → @Eq.{1} Real (ec85815_5526_1_606 P) (ec85815_5526_1_68 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_979 ec85815_5526_1_1104) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1931 P (ec85815_5526_1_68 P) (ec85815_5526_1_606 P) ec85815_5526_1_979 ec85815_5526_1_1104 (ec85815_5526_1_2314 P)

omit hf hc in
theorem ec85815_5526_1_2344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5526_1_926 → @LE.le.{0} Real Real.instLE (ec85815_5526_1_511 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_909 ec85815_5526_1_926) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1937 P (ec85815_5526_1_511 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5526_1_909 ec85815_5526_1_926 (ec85815_5526_1_2319 P)

omit hf hc in
theorem ec85815_5526_1_2364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_5526_1_66)) (Nat.mul (nat_lit 6) ec85815_5526_1_886) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1938 P ec85815_5526_1_66 ec85815_5526_1_886 (nat_lit 6) (ec85815_5526_1_2339 P)

omit hf hc in
theorem ec85815_5526_1_2365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_5526_1_66) (Nat.mul (nat_lit 256) ec85815_5526_1_884) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1936 P ec85815_5526_1_66 ec85815_5526_1_884 (nat_lit 256) (ec85815_5526_1_2341 P)

omit hf hc in
theorem ec85815_5526_1_2366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_519) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_762 ec85815_5526_1_159) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1926 P ec85815_5526_1_159 ec85815_5526_1_519 ec85815_5526_1_637 (ec85815_5526_1_2340 P)

omit hf hc in
theorem ec85815_5526_1_2367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) ec85815_5526_1_519 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_762 ec85815_5526_1_159) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1924 P ec85815_5526_1_159 ec85815_5526_1_519 ec85815_5526_1_637 (ec85815_5526_1_2340 P)

omit hf hc in
theorem ec85815_5526_1_2368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) ec85815_5526_1_159 ec85815_5526_1_637 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1925 P ec85815_5526_1_159 ec85815_5526_1_519 ec85815_5526_1_637 (ec85815_5526_1_2340 P)

omit hf hc in
theorem ec85815_5526_1_2369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (ec85815_5526_1_647 P) ec85815_5526_1_1165 → @Eq.{1} Real (ec85815_5526_1_647 P) (ec85815_5526_1_118 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_950 ec85815_5526_1_1165) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1931 P (ec85815_5526_1_118 P) (ec85815_5526_1_647 P) ec85815_5526_1_950 ec85815_5526_1_1165 (ec85815_5526_1_2334 P)

omit hf hc in
theorem ec85815_5526_1_2387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) ec85815_5526_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_762 ec85815_5526_1_102) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1924 P ec85815_5526_1_102 ec85815_5526_1_70 ec85815_5526_1_517 (ec85815_5526_1_2368 P)

omit hf hc in
theorem ec85815_5526_1_2388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) ec85815_5526_1_102 ec85815_5526_1_517 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1925 P ec85815_5526_1_102 ec85815_5526_1_70 ec85815_5526_1_517 (ec85815_5526_1_2368 P)

omit hf hc in
theorem ec85815_5526_1_2389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_70) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_762 ec85815_5526_1_102) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1926 P ec85815_5526_1_102 ec85815_5526_1_70 ec85815_5526_1_517 (ec85815_5526_1_2368 P)

omit hf hc in
theorem ec85815_5526_1_2393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_5526_1_519)) (Nat.mul (nat_lit 594) ec85815_5526_1_869) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1938 P ec85815_5526_1_519 ec85815_5526_1_869 (nat_lit 594) (ec85815_5526_1_2366 P)

omit hf hc in
theorem ec85815_5526_1_2394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_5526_1_519) (Nat.mul (nat_lit 100) ec85815_5526_1_863) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1936 P ec85815_5526_1_519 ec85815_5526_1_863 (nat_lit 100) (ec85815_5526_1_2367 P)

omit hf hc in
theorem ec85815_5526_1_2395 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) ec85815_5526_1_70 ec85815_5526_1_847 → @Eq.{1} Real ec85815_5526_1_70 ec85815_5526_1_132 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_902 ec85815_5526_1_847) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1931 P ec85815_5526_1_132 ec85815_5526_1_70 ec85815_5526_1_902 ec85815_5526_1_847 (ec85815_5526_1_2364 P)

omit hf hc in
theorem ec85815_5526_1_2396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) ec85815_5526_1_71 ec85815_5526_1_786 → @Eq.{1} Real ec85815_5526_1_71 ec85815_5526_1_519 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_869 ec85815_5526_1_786) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1931 P ec85815_5526_1_519 ec85815_5526_1_71 ec85815_5526_1_869 ec85815_5526_1_786 (ec85815_5526_1_2366 P)

omit hf hc in
theorem ec85815_5526_1_2406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec85815_5526_1_635 P) (ec85815_5526_1_78 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1086 ec85815_5526_1_1148) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2215 P (ec85815_5526_1_1924 P ec85815_5526_1_651 (ec85815_5526_1_78 P) (ec85815_5526_1_1869 P) (ec85815_5526_1_2121 P))

omit hf hc in
theorem ec85815_5526_1_2408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1086 ec85815_5526_1_1148) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2406 P (ec85815_5526_1_1097 P)

omit hf hc in
theorem ec85815_5526_1_2410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) ec85815_5526_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_762 ec85815_5526_1_6) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1924 P ec85815_5526_1_6 ec85815_5526_1_134 ec85815_5526_1_236 (ec85815_5526_1_2388 P)

omit hf hc in
theorem ec85815_5526_1_2411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) ec85815_5526_1_6 ec85815_5526_1_236 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1925 P ec85815_5526_1_6 ec85815_5526_1_134 ec85815_5526_1_236 (ec85815_5526_1_2388 P)

omit hf hc in
theorem ec85815_5526_1_2412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_134) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_762 ec85815_5526_1_6) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1926 P ec85815_5526_1_6 ec85815_5526_1_134 ec85815_5526_1_236 (ec85815_5526_1_2388 P)

omit hf hc in
theorem ec85815_5526_1_2414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) ec85815_5526_1_125 ec85815_5526_1_913 → @LE.le.{0} Real Real.instLE ec85815_5526_1_546 ec85815_5526_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_893 ec85815_5526_1_913) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1937 P ec85815_5526_1_546 ec85815_5526_1_125 ec85815_5526_1_893 ec85815_5526_1_913 (ec85815_5526_1_2393 P)

omit hf hc in
theorem ec85815_5526_1_2436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5526_1_1498) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1929 P ec85815_5526_1_1498 Bool.false (nat_lit 65535) (ec85815_5526_1_2408 P)

omit hf hc in
theorem ec85815_5526_1_2437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_71) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_762 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1926 P (nat_lit 1) ec85815_5526_1_71 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2517561785331727992)) (ec85815_5526_1_2411 P)

omit hf hc in
theorem ec85815_5526_1_2438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) ec85815_5526_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_762 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1924 P (nat_lit 1) ec85815_5526_1_71 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2517561785331727992)) (ec85815_5526_1_2411 P)

omit hf hc in
theorem ec85815_5526_1_2439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_5526_1_134)) (Nat.mul (nat_lit 69) ec85815_5526_1_822) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1938 P ec85815_5526_1_134 ec85815_5526_1_822 (nat_lit 69) (ec85815_5526_1_2412 P)

omit hf hc in
theorem ec85815_5526_1_2440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_5526_1_134) (Nat.mul (nat_lit 1048576) ec85815_5526_1_827) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1936 P ec85815_5526_1_134 ec85815_5526_1_827 (nat_lit 1048576) (ec85815_5526_1_2410 P)

omit hf hc in
theorem ec85815_5526_1_2452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5526_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add (nat_lit 0) ec85815_5526_1_827) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1932 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5526_1_134 (nat_lit 0) ec85815_5526_1_827 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_5526_1_1928 P)) (ec85815_5526_1_2410 P)

omit hf hc in
theorem ec85815_5526_1_2453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add (nat_lit 0) ec85815_5526_1_827) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2452 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hf hc in
theorem ec85815_5526_1_2454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_5526_1_71)) (Nat.mul (nat_lit 6) ec85815_5526_1_791) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1938 P ec85815_5526_1_71 ec85815_5526_1_791 (nat_lit 6) (ec85815_5526_1_2437 P)

omit hf hc in
theorem ec85815_5526_1_2455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) ec85815_5526_1_544 ec85815_5526_1_883 → @LT.lt.{0} Real Real.instLT ec85815_5526_1_197 ec85815_5526_1_544 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_839 ec85815_5526_1_883) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1932 P ec85815_5526_1_197 ec85815_5526_1_544 ec85815_5526_1_839 ec85815_5526_1_883 (ec85815_5526_1_2439 P)

omit hf hc in
theorem ec85815_5526_1_2469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.mul (Nat.succ (nat_lit 170078372138921983)) ec85815_5526_1_831) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1929 P ec85815_5526_1_831 Bool.true (nat_lit 170078372138921983) (ec85815_5526_1_2453 P)

omit hf hc in
theorem ec85815_5526_1_2470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_70) ec85815_5526_1_840 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5526_1_144 ec85815_5526_1_70)) (Nat.add ec85815_5526_1_817 ec85815_5526_1_840) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1930 P ec85815_5526_1_144 ec85815_5526_1_70 ec85815_5526_1_817 ec85815_5526_1_840 (ec85815_5526_1_2454 P)

omit hf hc in
theorem ec85815_5526_1_2491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_5526_1_635 P) (ec85815_5526_1_606 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1113 ec85815_5526_1_1080) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2188 P (ec85815_5526_1_2190 P)

omit hf hc in
theorem ec85815_5526_1_2492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1113 ec85815_5526_1_1080) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2491 P (ec85815_5526_1_628 P)

omit hf hc in
theorem ec85815_5526_1_2513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5526_1_1470) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1929 P ec85815_5526_1_1470 Bool.false (nat_lit 65535) (ec85815_5526_1_2492 P)

omit hf hc in
theorem ec85815_5526_1_2523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_5526_1_647 P) (ec85815_5526_1_118 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_950 ec85815_5526_1_1165) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2369 P (ec85815_5526_1_1924 P ec85815_5526_1_674 (ec85815_5526_1_647 P) (ec85815_5526_1_1880 P) (ec85815_5526_1_2114 P))

omit hf hc in
theorem ec85815_5526_1_2525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_950 ec85815_5526_1_1165) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2523 P (ec85815_5526_1_1253 P)

omit hf hc in
theorem ec85815_5526_1_2538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5526_1_1473) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1929 P ec85815_5526_1_1473 Bool.false (nat_lit 65535) (ec85815_5526_1_2525 P)

omit hf hc in
theorem ec85815_5526_1_2558 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) ec85815_5526_1_1547 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1486 ec85815_5526_1_1547) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1933 P ec85815_5526_1_1486 ec85815_5526_1_1547 Bool.false Bool.false (ec85815_5526_1_2538 P)

omit hf hc in
theorem ec85815_5526_1_2586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_5526_1_529 P) (ec85815_5526_1_166 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1085 ec85815_5526_1_1040) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2244 P (ec85815_5526_1_2232 P)

omit hf hc in
theorem ec85815_5526_1_2587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1085 ec85815_5526_1_1040) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2586 P (ec85815_5526_1_431 P)

omit hf hc in
theorem ec85815_5526_1_2593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_5526_1_606 P) (ec85815_5526_1_68 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_979 ec85815_5526_1_1104) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2342 P (ec85815_5526_1_2172 P)

omit hf hc in
theorem ec85815_5526_1_2600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_979 ec85815_5526_1_1104) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2593 P (ec85815_5526_1_1041 P)

omit hf hc in
theorem ec85815_5526_1_2602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.mul (Nat.succ (nat_lit 41403478179839)) ec85815_5526_1_1446) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1929 P ec85815_5526_1_1446 Bool.false (nat_lit 41403478179839) (ec85815_5526_1_2587 P)

omit hf hc in
theorem ec85815_5526_1_2612 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5526_1_1435) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1929 P ec85815_5526_1_1435 Bool.false (nat_lit 65535) (ec85815_5526_1_2600 P)

omit hf hc in
theorem ec85815_5526_1_2618 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) ec85815_5526_1_1485 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1459 ec85815_5526_1_1485) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1933 P ec85815_5526_1_1459 ec85815_5526_1_1485 Bool.false Bool.false (ec85815_5526_1_2602 P)

omit hf hc in
theorem ec85815_5526_1_2620 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) ec85815_5526_1_1523 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1449 ec85815_5526_1_1523) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1933 P ec85815_5526_1_1449 ec85815_5526_1_1523 Bool.false Bool.false (ec85815_5526_1_2612 P)

omit hf hc in
theorem ec85815_5526_1_2632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec85815_5526_1_760 P) (ec85815_5526_1_603 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_969 ec85815_5526_1_1018) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2297 P (ec85815_5526_1_2251 P)

omit hf hc in
theorem ec85815_5526_1_2652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_5526_1_603 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1006 ec85815_5526_1_960) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2271 P (ec85815_5526_1_2313 P)

omit hf hc in
theorem ec85815_5526_1_2654 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1006 ec85815_5526_1_960) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2652 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_5526_1_603 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_5526_1_485 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))))

omit hf hc in
theorem ec85815_5526_1_2667 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) ec85815_5526_1_1750 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1410 ec85815_5526_1_1750) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1933 P ec85815_5526_1_1410 ec85815_5526_1_1750 Bool.false Bool.false (ec85815_5526_1_2654 P)

omit hf hc in
theorem ec85815_5526_1_2676 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec85815_5526_1_511 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_909 ec85815_5526_1_926) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2344 P (ec85815_5526_1_2293 P)

omit hf hc in
theorem ec85815_5526_1_2677 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_909 ec85815_5526_1_926) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2676 P (ec85815_5526_1_60 P)

omit hf hc in
theorem ec85815_5526_1_2689 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.mul (Nat.succ (nat_lit 631766939)) ec85815_5526_1_1373) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1929 P ec85815_5526_1_1373 Bool.false (nat_lit 631766939) (ec85815_5526_1_2677 P)

omit hf hc in
theorem ec85815_5526_1_2699 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1486 ec85815_5526_1_1547) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2558 P (ec85815_5526_1_2132 P)

omit hf hc in
theorem ec85815_5526_1_2705 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) ec85815_5526_1_1408 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1388 ec85815_5526_1_1408) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1933 P ec85815_5526_1_1388 ec85815_5526_1_1408 Bool.false Bool.true (ec85815_5526_1_2689 P)

omit hf hc in
theorem ec85815_5526_1_2716 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) ec85815_5526_1_1811 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1760 ec85815_5526_1_1811) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1933 P ec85815_5526_1_1760 ec85815_5526_1_1811 Bool.false Bool.false (ec85815_5526_1_2699 P)

omit hf hc in
theorem ec85815_5526_1_2725 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_760 P) ec85815_5526_1_220) (Nat.add ec85815_5526_1_981 ec85815_5526_1_834) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2296 P (ec85815_5526_1_2440 P)

omit hf hc in
theorem ec85815_5526_1_2752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec85815_5526_1_70 ec85815_5526_1_132 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_902 ec85815_5526_1_847) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2395 P (ec85815_5526_1_2387 P)

omit hf hc in
theorem ec85815_5526_1_2753 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_902 ec85815_5526_1_847) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2752 P ec85815_5526_1_199

omit hf hc in
theorem ec85815_5526_1_2754 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec85815_5526_1_546 ec85815_5526_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_893 ec85815_5526_1_913) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2414 P (ec85815_5526_1_2365 P)

omit hf hc in
theorem ec85815_5526_1_2755 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_893 ec85815_5526_1_913) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2754 P ec85815_5526_1_381

omit hf hc in
theorem ec85815_5526_1_2770 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.mul (Nat.succ (nat_lit 12421043453951999)) ec85815_5526_1_1310) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1929 P ec85815_5526_1_1310 Bool.false (nat_lit 12421043453951999) (ec85815_5526_1_2753 P)

omit hf hc in
theorem ec85815_5526_1_2771 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.mul (Nat.succ (nat_lit 291118205951999)) ec85815_5526_1_1338) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1929 P ec85815_5526_1_1338 Bool.false (nat_lit 291118205951999) (ec85815_5526_1_2755 P)

omit hf hc in
theorem ec85815_5526_1_2776 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec85815_5526_1_71 ec85815_5526_1_519 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_869 ec85815_5526_1_786) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2396 P (ec85815_5526_1_2438 P)

omit hf hc in
theorem ec85815_5526_1_2777 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_869 ec85815_5526_1_786) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2776 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit hf hc in
theorem ec85815_5526_1_2786 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) ec85815_5526_1_1767 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1352 ec85815_5526_1_1767) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1933 P ec85815_5526_1_1352 ec85815_5526_1_1767 Bool.false Bool.false (ec85815_5526_1_2771 P)

omit hf hc in
theorem ec85815_5526_1_2793 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.mul (Nat.succ (nat_lit 74526260723711999)) ec85815_5526_1_1267) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1929 P ec85815_5526_1_1267 Bool.false (nat_lit 74526260723711999) (ec85815_5526_1_2777 P)

omit hf hc in
theorem ec85815_5526_1_2794 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec85815_5526_1_197 ec85815_5526_1_544 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_839 ec85815_5526_1_883) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2455 P (ec85815_5526_1_2394 P)

omit hf hc in
theorem ec85815_5526_1_2795 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_839 ec85815_5526_1_883) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2794 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit hf hc in
theorem ec85815_5526_1_2801 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5526_1_144 ec85815_5526_1_70)) (Nat.add ec85815_5526_1_817 ec85815_5526_1_840) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2470 P (ec85815_5526_1_2389 P)

omit hf hc in
theorem ec85815_5526_1_2806 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.mul (Nat.succ (nat_lit 2474504750591999)) ec85815_5526_1_1298) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1929 P ec85815_5526_1_1298 Bool.true (nat_lit 2474504750591999) (ec85815_5526_1_2795 P)

omit hf hc in
theorem ec85815_5526_1_2807 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) ec85815_5526_1_1330 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1285 ec85815_5526_1_1330) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1933 P ec85815_5526_1_1285 ec85815_5526_1_1330 Bool.false Bool.false (ec85815_5526_1_2793 P)

omit hf hc in
theorem ec85815_5526_1_2815 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) ec85815_5526_1_65 ec85815_5526_1_1205 → @Eq.{1} Real ec85815_5526_1_65 ec85815_5526_1_361 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1276 ec85815_5526_1_1205) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1931 P ec85815_5526_1_361 ec85815_5526_1_65 ec85815_5526_1_1276 ec85815_5526_1_1205 (ec85815_5526_1_2801 P)

omit hf hc in
theorem ec85815_5526_1_2817 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) ec85815_5526_1_1695 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1319 ec85815_5526_1_1695) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1933 P ec85815_5526_1_1319 ec85815_5526_1_1695 Bool.true Bool.true (ec85815_5526_1_2806 P)

omit hf hc in
theorem ec85815_5526_1_2861 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec85815_5526_1_65 ec85815_5526_1_361 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1276 ec85815_5526_1_1205) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2815 P (ec85815_5526_1_1924 P ec85815_5526_1_734 ec85815_5526_1_65 (ec85815_5526_1_1913 P) (ec85815_5526_1_1927 P))

omit hf hc in
theorem ec85815_5526_1_2863 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1276 ec85815_5526_1_1205) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2861 P ec85815_5526_1_370

omit hf hc in
theorem ec85815_5526_1_2866 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.mul (Nat.succ (nat_lit 12421043453951999)) ec85815_5526_1_1579) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1929 P ec85815_5526_1_1579 Bool.false (nat_lit 12421043453951999) (ec85815_5526_1_2863 P)

omit hf hc in
theorem ec85815_5526_1_2884 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) ec85815_5526_1_1633 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1595 ec85815_5526_1_1633) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1933 P ec85815_5526_1_1595 ec85815_5526_1_1633 Bool.false Bool.false (ec85815_5526_1_2866 P)

omit hf hc in
theorem ec85815_5526_1_2885 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1449 ec85815_5526_1_1523) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2620 P (ec85815_5526_1_2298 P)

omit hf hc in
theorem ec85815_5526_1_2920 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5526_1_797 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_760 P) ec85815_5526_1_220) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1138 ec85815_5526_1_1336) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2182 P (ec85815_5526_1_2725 P)

omit hf hc in
theorem ec85815_5526_1_2921 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1138 ec85815_5526_1_1336) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2920 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_5526_1_760 P)).2.1 (ec85815_5526_1_1592 P))

omit hf hc in
theorem ec85815_5526_1_2936 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) ec85815_5526_1_874 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1588 ec85815_5526_1_874) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1933 P ec85815_5526_1_1588 ec85815_5526_1_874 Bool.true Bool.true (ec85815_5526_1_2921 P)

omit hf hc in
theorem ec85815_5526_1_2972 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1459 ec85815_5526_1_1485) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2618 P (ec85815_5526_1_2513 P)

omit hf hc in
theorem ec85815_5526_1_2986 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) ec85815_5526_1_1817 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1739 ec85815_5526_1_1817) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1933 P ec85815_5526_1_1739 ec85815_5526_1_1817 Bool.false Bool.false (ec85815_5526_1_2972 P)

omit hf hc in
theorem ec85815_5526_1_3083 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1588 ec85815_5526_1_874) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2936 P (ec85815_5526_1_2469 P)

omit hf hc in
theorem ec85815_5526_1_3089 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) ec85815_5526_1_1792 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1690 ec85815_5526_1_1792) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1933 P ec85815_5526_1_1690 ec85815_5526_1_1792 Bool.true Bool.true (ec85815_5526_1_3083 P)

omit hf hc in
theorem ec85815_5526_1_3121 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1410 ec85815_5526_1_1750) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2667 P (ec85815_5526_1_2885 P)

omit hf hc in
theorem ec85815_5526_1_3126 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1285 ec85815_5526_1_1330) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2807 P (ec85815_5526_1_2770 P)

omit hf hc in
theorem ec85815_5526_1_3293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1595 ec85815_5526_1_1633) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2884 P (ec85815_5526_1_3126 P)

omit hf hc in
theorem ec85815_5526_1_3306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1739 ec85815_5526_1_1817) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2986 P (ec85815_5526_1_3121 P)

omit hf hc in
theorem ec85815_5526_1_3350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1760 ec85815_5526_1_1811) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2716 P (ec85815_5526_1_3293 P)

omit hf hc in
theorem ec85815_5526_1_3353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) ec85815_5526_1_1953 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1897 ec85815_5526_1_1953) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1933 P ec85815_5526_1_1897 ec85815_5526_1_1953 Bool.false Bool.true (ec85815_5526_1_3350 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


