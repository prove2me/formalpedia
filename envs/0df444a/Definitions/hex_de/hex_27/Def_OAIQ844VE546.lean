-- Prove2me | Definitions.hex_de.hex_27.Def_OAIQ844VE546
-- name    : OAIQ844VE546
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T06:05:42.591426+00:00
-- url     : https://prove2.me/theorems/de2751c5-cd31-5cd6-9deb-6166f94e4006
-- title:
--   Definitions bundle OAIQ844VE546 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 152 declarations of OpenAI's Lean: 56 definitions and 96 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1034`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_1048`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_577`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_614`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_666`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_701`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_434`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_438`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_453`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_458`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_466`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_477`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_478`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_486`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_493`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_496`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_504`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_505`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_508`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_509`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_510`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_527`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_538`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_542`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_543`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_556`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_571`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_573`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_579`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_580`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_586`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_629`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_633`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_652`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_657`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_658`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_660`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_662`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_665`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_6426_1_666` and 16 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ElementaryTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ElementaryTransport.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_TransportSchedule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportSchedule.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE528`, `OAIQ844VE530`, `OAIQ844VE531`, `OAIQ844VE532`, `OAIQ844VE533`, `OAIQ844VE534` and `OAIQ844VE535` of this split.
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
import Definitions.hex_e7.hex_9a.Def_OAIQ844VE528
import Definitions.hex_b6.hex_8f.Def_OAIQ844VE530
import Definitions.hex_b6.hex_13.Def_OAIQ844VE531
import Definitions.hex_2a.hex_78.Def_OAIQ844VE532
import Definitions.hex_0a.hex_67.Def_OAIQ844VE533
import Definitions.hex_87.hex_57.Def_OAIQ844VE534
import Definitions.hex_ed.hex_82.Def_OAIQ844VE535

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
theorem ec85815_5526_1_2233 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5526_1_705 P) (ec85815_5526_1_684 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add ec85815_5526_1_1183 ec85815_5526_1_1158) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1969 P C f i (ec85815_5526_1_684 P) (ec85815_5526_1_705 P) ec85815_5526_1_1183 ec85815_5526_1_1158 (ec85815_5526_1_2117 P C f i) (ec85815_5526_1_1960 P C f i ec85815_5526_1_672 (ec85815_5526_1_705 P) (ec85815_5526_1_1896 P C f i) (ec85815_5526_1_2116 P C f i))

omit hf hc in
theorem ec85815_5526_1_2234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add ec85815_5526_1_1183 ec85815_5526_1_1158) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2233 P C f i (ec85815_5526_1_694 P)

omit hf hc in
theorem ec85815_5526_1_2258 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.mul (Nat.succ (nat_lit 199)) ec85815_5526_1_1526) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1970 P C f i ec85815_5526_1_1526 Bool.false (nat_lit 199) (ec85815_5526_1_2234 P C f i)

omit hf hc in
theorem ec85815_5526_1_2283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) ec85815_5526_1_1487 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add ec85815_5526_1_1530 ec85815_5526_1_1487) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1966 P C f i ec85815_5526_1_1530 ec85815_5526_1_1487 Bool.false Bool.false (ec85815_5526_1_2258 P C f i)

omit hf hc in
theorem ec85815_5526_1_2372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 220) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 220) ec85815_5526_1_970) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1972 P C f i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5526_1_970 (nat_lit 220) (ec85815_5526_1_2336 P C f i)

omit hf hc in
theorem ec85815_5526_1_2397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_61 P))) ec85815_5526_1_1002 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1973 P C f i (ec85815_5526_1_61 P) ec85815_5526_1_1002 (ec85815_5526_1_2372 P C f i)

omit hf hc in
theorem ec85815_5526_1_2424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) (ec85815_5526_1_638 P) ec85815_5526_1_1052 → @Eq.{1} Real (ec85815_5526_1_638 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_61 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add ec85815_5526_1_1002 ec85815_5526_1_1052) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1969 P C f i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_61 P)) (ec85815_5526_1_638 P) ec85815_5526_1_1002 ec85815_5526_1_1052 (ec85815_5526_1_2397 P C f i)

omit hf hc in
theorem ec85815_5526_1_2446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) ec85815_5526_1_220 ec85815_5526_1_739 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_914 P C) ec85815_5526_1_220) (Nat.add ec85815_5526_1_769 ec85815_5526_1_739) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1999 P C f i ec85815_5526_1_220 ec85815_5526_1_769 ec85815_5526_1_739 (ec85815_5526_1_2419 P C f i)

omit hf hc in
theorem ec85815_5526_1_2447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (ec85815_5526_1_914 P C) ec85815_5526_1_769 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_914 P C) (ec85815_5526_1_914 P C)) (Nat.add ec85815_5526_1_769 ec85815_5526_1_769) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1999 P C f i (ec85815_5526_1_914 P C) ec85815_5526_1_769 ec85815_5526_1_769 (ec85815_5526_1_2419 P C f i)

omit hf hc in
theorem ec85815_5526_1_2483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_5526_1_134) (Nat.mul (nat_lit 1048576) ec85815_5526_1_720) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1993 P C f i ec85815_5526_1_134 ec85815_5526_1_720 (nat_lit 1048576) (ec85815_5526_1_2460 P C f i)

omit hf hc in
theorem ec85815_5526_1_2692 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5526_1_638 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_61 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add ec85815_5526_1_1002 ec85815_5526_1_1052) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2424 P C f i (ec85815_5526_1_2261 P C f i)

omit hf hc in
theorem ec85815_5526_1_2695 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add ec85815_5526_1_1002 ec85815_5526_1_1052) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2692 P C f i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_5526_1_638 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 220) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_5526_1_533 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 220) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec85815_5526_1_493 Bool.false (nat_lit 220) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 220)))))

omit hf hc in
theorem ec85815_5526_1_2711 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.mul (Nat.succ (nat_lit 49)) ec85815_5526_1_1430) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1970 P C f i ec85815_5526_1_1430 Bool.false (nat_lit 49) (ec85815_5526_1_2695 P C f i)

omit hf hc in
theorem ec85815_5526_1_2728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) ec85815_5526_1_1488 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add ec85815_5526_1_1440 ec85815_5526_1_1488) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1966 P C f i ec85815_5526_1_1440 ec85815_5526_1_1488 Bool.false Bool.false (ec85815_5526_1_2711 P C f i)

omit hf hc in
theorem ec85815_5526_1_2766 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) ec85815_5526_1_392 (ec85815_5526_1_1441 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2029 P C i ec85815_5526_1_392 (ec85815_5526_1_845 P C) (ec85815_5526_1_1441 P) (ec85815_5526_1_2745 P C i)

omit hf hc in
theorem ec85815_5526_1_2800 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_914 P C) (ec85815_5526_1_914 P C)) (Nat.add ec85815_5526_1_769 ec85815_5526_1_769) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2447 P C f i (ec85815_5526_1_2419 P C f i)

omit hf hc in
theorem ec85815_5526_1_2841 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add ec85815_5526_1_1530 ec85815_5526_1_1487) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2283 P C f i (ec85815_5526_1_2588 P C f i)

omit hf hc in
theorem ec85815_5526_1_2844 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_914 P C) ec85815_5526_1_220) (Nat.add ec85815_5526_1_769 ec85815_5526_1_739) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2446 P C f i (ec85815_5526_1_2483 P C f i)

omit hf hc in
theorem ec85815_5526_1_3020 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT (ec85815_5526_1_991 P C) (ec85815_5526_1_1069 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_910 ec85815_5526_1_1211) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2324 P C f i (ec85815_5526_1_2844 P C f i)

omit hf hc in
theorem ec85815_5526_1_3026 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_910 ec85815_5526_1_1211) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3020 P C f i (ec85815_5526_1_1804 P C)

omit hf hc in
theorem ec85815_5526_1_3030 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5526_1_1399 P C) (ec85815_5526_1_924 P C (ec85815_5526_1_914 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_795 ec85815_5526_1_1213) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2425 P C f i (ec85815_5526_1_2800 P C f i)

omit hf hc in
theorem ec85815_5526_1_3033 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_795 ec85815_5526_1_1213) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3030 P C f i (ec85815_5526_1_933 P C (ec85815_5526_1_914 P C))

omit hf hc in
theorem ec85815_5526_1_3035 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) ec85815_5526_1_1390 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1475 ec85815_5526_1_1390) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1984 P C f i ec85815_5526_1_1475 ec85815_5526_1_1390 Bool.true Bool.true (ec85815_5526_1_3026 P C f i)

omit hf hc in
theorem ec85815_5526_1_3052 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add ec85815_5526_1_1440 ec85815_5526_1_1488) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2728 P C f i (ec85815_5526_1_2585 P C f i)

omit hf hc in
theorem ec85815_5526_1_3153 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1426 ec85815_5526_1_1445) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2503 P C f i (ec85815_5526_1_3033 P C f i)

omit hf hc in
theorem ec85815_5526_1_3249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add ec85815_5526_1_1398 ec85815_5526_1_1734) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2797 P C f i (ec85815_5526_1_3052 P C f i)

omit hf hc in
theorem ec85815_5526_1_3278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add ec85815_5526_1_1521 ec85815_5526_1_1757) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3100 P C f i (ec85815_5526_1_2841 P C f i)

omit hf hc in
theorem ec85815_5526_1_3283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) ec85815_5526_1_1887 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add ec85815_5526_1_1837 ec85815_5526_1_1887) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1966 P C f i ec85815_5526_1_1837 ec85815_5526_1_1887 Bool.true Bool.false (ec85815_5526_1_3278 P C f i)

omit hf hc in
theorem ec85815_5526_1_3349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add ec85815_5526_1_1740 ec85815_5526_1_1718) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3113 P C f i (ec85815_5526_1_3153 P C f i)

omit hf hc in
theorem ec85815_5526_1_3358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add ec85815_5526_1_1726 ec85815_5526_1_1809) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3050 P C f i (ec85815_5526_1_3249 P C f i)

omit hf hc in
theorem ec85815_5526_1_3413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add ec85815_5526_1_1837 ec85815_5526_1_1887) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_3283 P C f i (ec85815_5526_1_3358 P C f i)

omit hf hc in
theorem ec85815_5526_1_3417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) ec85815_5526_1_2072 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1958 P C f i) (Nat.add ec85815_5526_1_1998 ec85815_5526_1_2072) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1966 P C f i ec85815_5526_1_1998 ec85815_5526_1_2072 Bool.true Bool.true (ec85815_5526_1_3413 P C f i)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_434 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_61

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_438 :
    Nat :=
  Nat.mul (nat_lit 594) ec85815_6426_1_434

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_453 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_156

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_458 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_167

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_466 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_6426_1_458

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_477 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_193

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_478 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_201

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_486 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_219

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_493 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_226

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_496 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_243

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_504 :
    Nat :=
  Nat.mul (nat_lit 5) ec85815_6426_1_496

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_505 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_259

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_508 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_264

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_509 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_264

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_510 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_267

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_527 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_300

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_538 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_315

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_542 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_320

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_543 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_320

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_556 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_342

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_571 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_371

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_573 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_376

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_579 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_379

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_580 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_379

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_586 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_392

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_629 :
    Nat :=
  Nat.add ec85815_6426_1_466 ec85815_6426_1_453

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_633 :
    Nat :=
  ec85815_6426_1_21 ec85815_6426_1_629

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_652 :
    Nat :=
  Nat.add ec85815_6426_1_509 ec85815_6426_1_510

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_657 :
    Nat :=
  Nat.add ec85815_6426_1_527 ec85815_6426_1_504

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_658 :
    Nat :=
  ec85815_6426_1_27 ec85815_6426_1_657

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_660 :
    Nat :=
  Nat.add ec85815_6426_1_556 ec85815_6426_1_486

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_662 :
    Nat :=
  Nat.add ec85815_6426_1_508 ec85815_6426_1_538

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_665 :
    Nat :=
  ec85815_6426_1_22 ec85815_6426_1_660

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_666 :
    Nat :=
  Nat.add ec85815_6426_1_477 ec85815_6426_1_571

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_667 :
    Nat :=
  ec85815_6426_1_22 ec85815_6426_1_662

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_668 :
    Nat :=
  ec85815_6426_1_34 ec85815_6426_1_666

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_672 :
    Nat :=
  Nat.add ec85815_6426_1_580 ec85815_6426_1_478

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_675 :
    Nat :=
  ec85815_6426_1_21 ec85815_6426_1_672

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_689 :
    Nat :=
  Nat.add ec85815_6426_1_587 ec85815_6426_1_512

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_691 :
    Nat :=
  ec85815_6426_1_22 ec85815_6426_1_689

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_705 :
    Nat :=
  Nat.add ec85815_6426_1_573 ec85815_6426_1_579

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_707 :
    Nat :=
  ec85815_6426_1_21 ec85815_6426_1_705

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_723 :
    Nat :=
  Nat.add ec85815_6426_1_505 ec85815_6426_1_652

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_724 :
    Nat :=
  ec85815_6426_1_22 ec85815_6426_1_723

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_731 :
    Nat :=
  Nat.add ec85815_6426_1_513 ec85815_6426_1_659

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_732 :
    Nat :=
  ec85815_6426_1_22 ec85815_6426_1_731

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_761 :
    Nat :=
  Nat.add ec85815_6426_1_665 ec85815_6426_1_675

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_777 :
    Nat :=
  Nat.add ec85815_6426_1_732 ec85815_6426_1_691

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_783 :
    Nat :=
  Nat.add ec85815_6426_1_734 ec85815_6426_1_743

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_814 :
    Nat :=
  Nat.add ec85815_6426_1_777 ec85815_6426_1_783

omit hf hc in
theorem ec85815_6426_1_918 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_340 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_392) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_392 (ec85815_6426_1_340 f) (ec85815_6426_1_847 P C f ν) (ec85815_6426_1_904 P C f ν)

omit hf hc in
theorem ec85815_6426_1_944 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_121 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_379) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_379 (ec85815_6426_1_121 P) (ec85815_6426_1_843 P C f ν) (ec85815_6426_1_933 P C f ν)

omit hf hc in
theorem ec85815_6426_1_946 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_121 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_379) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_379 (ec85815_6426_1_121 P) (ec85815_6426_1_843 P C f ν) (ec85815_6426_1_933 P C f ν)

omit hf hc in
theorem ec85815_6426_1_957 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (ec85815_6426_1_68 P) ec85815_6426_1_478 → @LE.le.{0} Real Real.instLE (ec85815_6426_1_121 P) (ec85815_6426_1_68 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_580 ec85815_6426_1_478) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_866 P C f ν (ec85815_6426_1_121 P) (ec85815_6426_1_68 P) ec85815_6426_1_580 ec85815_6426_1_478 (ec85815_6426_1_944 P C f ν)

omit hf hc in
theorem ec85815_6426_1_960 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_261) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_376) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_376 ec85815_6426_1_261 (ec85815_6426_1_831 P C f ν) (ec85815_6426_1_945 P C f ν)

omit hf hc in
theorem ec85815_6426_1_971 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (ec85815_6426_1_121 P) ec85815_6426_1_579 → @LE.le.{0} Real Real.instLE ec85815_6426_1_261 (ec85815_6426_1_121 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_573 ec85815_6426_1_579) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_866 P C f ν ec85815_6426_1_261 (ec85815_6426_1_121 P) ec85815_6426_1_573 ec85815_6426_1_579 (ec85815_6426_1_960 P C f ν)

omit hf hc in
theorem ec85815_6426_1_979 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_48 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_371) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_371 (ec85815_6426_1_48 P) (ec85815_6426_1_815 P C f ν) (ec85815_6426_1_961 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1044 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_47 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_342) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_342 (ec85815_6426_1_47 P) (ec85815_6426_1_804 P C f ν) (ec85815_6426_1_1032 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1052 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (ec85815_6426_1_73 P) ec85815_6426_1_486 → @LE.le.{0} Real Real.instLE (ec85815_6426_1_47 P) (ec85815_6426_1_73 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_556 ec85815_6426_1_486) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_866 P C f ν (ec85815_6426_1_47 P) (ec85815_6426_1_73 P) ec85815_6426_1_556 ec85815_6426_1_486 (ec85815_6426_1_1044 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1064 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_223 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_320) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_320 (ec85815_6426_1_223 f) (ec85815_6426_1_798 P C f ν) (ec85815_6426_1_1056 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1065 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_223 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_320) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_320 (ec85815_6426_1_223 f) (ec85815_6426_1_798 P C f ν) (ec85815_6426_1_1056 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1079 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_276 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_315) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_315 (ec85815_6426_1_276 P) (ec85815_6426_1_794 P C f ν) (ec85815_6426_1_1066 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1083 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @LE.le.{0} Real Real.instLE ec85815_6426_1_261 (ec85815_6426_1_121 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_573 ec85815_6426_1_579) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_971 P C f ν (ec85815_6426_1_946 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1115 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_52 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_300) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_300 (ec85815_6426_1_52 P) (ec85815_6426_1_781 P C ν) (ec85815_6426_1_1103 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1122 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (ec85815_6426_1_296 P) ec85815_6426_1_504 → @Eq.{1} Real (ec85815_6426_1_296 P) (ec85815_6426_1_52 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_527 ec85815_6426_1_504) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_862 P C f ν (ec85815_6426_1_52 P) (ec85815_6426_1_296 P) ec85815_6426_1_527 ec85815_6426_1_504 (ec85815_6426_1_1115 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1157 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_131 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_267) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_267 (ec85815_6426_1_131 P C) (ec85815_6426_1_763 P C) (ec85815_6426_1_1146 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1170 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_288 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_264) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_264 (ec85815_6426_1_288 P) (ec85815_6426_1_749 P C) (ec85815_6426_1_1155 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1171 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_288 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_264) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_264 (ec85815_6426_1_288 P) (ec85815_6426_1_749 P C) (ec85815_6426_1_1155 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1175 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (ec85815_6426_1_131 P C) ec85815_6426_1_510 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_288 P) (ec85815_6426_1_131 P C)) (Nat.add ec85815_6426_1_509 ec85815_6426_1_510) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_864 P C f ν (ec85815_6426_1_288 P) (ec85815_6426_1_131 P C) ec85815_6426_1_509 ec85815_6426_1_510 (ec85815_6426_1_1170 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1176 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (ec85815_6426_1_276 P) ec85815_6426_1_538 → @Eq.{1} Real (ec85815_6426_1_288 P) (ec85815_6426_1_276 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_508 ec85815_6426_1_538) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_870 P C f ν (ec85815_6426_1_288 P) (ec85815_6426_1_276 P) ec85815_6426_1_508 ec85815_6426_1_538 (ec85815_6426_1_1171 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1178 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_327 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_259) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_259 (ec85815_6426_1_327 P C) (ec85815_6426_1_728 P) (ec85815_6426_1_1169 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1183 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_286 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_243) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_243 (ec85815_6426_1_286 P) (ec85815_6426_1_696 P) (ec85815_6426_1_1179 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1185 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_288 P) (ec85815_6426_1_131 P C)) ec85815_6426_1_652 → @Eq.{1} Real (ec85815_6426_1_327 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_288 P) (ec85815_6426_1_131 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_505 ec85815_6426_1_652) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_870 P C f ν (ec85815_6426_1_327 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_288 P) (ec85815_6426_1_131 P C)) ec85815_6426_1_505 ec85815_6426_1_652 (ec85815_6426_1_1178 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1189 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_6426_1_286 P)) (Nat.mul (nat_lit 5) ec85815_6426_1_496) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_868 P C f ν (ec85815_6426_1_286 P) ec85815_6426_1_496 (nat_lit 5) (ec85815_6426_1_1183 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_294 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_226) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_226 (ec85815_6426_1_294 P) (ec85815_6426_1_650 P) (ec85815_6426_1_1184 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1194 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (ec85815_6426_1_294 P) ec85815_6426_1_493 → @Eq.{1} Real (ec85815_6426_1_294 P) (ec85815_6426_1_286 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_497 ec85815_6426_1_493) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_862 P C f ν (ec85815_6426_1_286 P) (ec85815_6426_1_294 P) ec85815_6426_1_497 ec85815_6426_1_493 (ec85815_6426_1_1182 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1196 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_73 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_219) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_219 (ec85815_6426_1_73 P) (ec85815_6426_1_631 P) (ec85815_6426_1_1193 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1198 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_73 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_219) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_219 (ec85815_6426_1_73 P) (ec85815_6426_1_631 P) (ec85815_6426_1_1193 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1202 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_68 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_201) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_201 (ec85815_6426_1_68 P) (ec85815_6426_1_607 P) (ec85815_6426_1_1197 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1209 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_235 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_193) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_193 (ec85815_6426_1_235 P) (ec85815_6426_1_524 P) (ec85815_6426_1_1203 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1215 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (ec85815_6426_1_48 P) ec85815_6426_1_571 → @LE.le.{0} Real Real.instLE (ec85815_6426_1_235 P) (ec85815_6426_1_48 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_477 ec85815_6426_1_571) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_866 P C f ν (ec85815_6426_1_235 P) (ec85815_6426_1_48 P) ec85815_6426_1_477 ec85815_6426_1_571 (ec85815_6426_1_1209 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1224 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_43) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_167) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_167 ec85815_6426_1_43 ec85815_6426_1_423 (ec85815_6426_1_1213 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1227 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) ec85815_6426_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_156) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_156 ec85815_6426_1_37 ec85815_6426_1_381 (ec85815_6426_1_1223 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_6426_1_43)) (Nat.mul (nat_lit 6) ec85815_6426_1_458) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_867 P C f ν ec85815_6426_1_43 ec85815_6426_1_458 (nat_lit 6) (ec85815_6426_1_1224 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1239 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) ec85815_6426_1_37 ec85815_6426_1_453 → @Eq.{1} Real ec85815_6426_1_37 ec85815_6426_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_466 ec85815_6426_1_453) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_862 P C f ν ec85815_6426_1_86 ec85815_6426_1_37 ec85815_6426_1_466 ec85815_6426_1_453 (ec85815_6426_1_1231 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1241 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_227) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_61) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_61 ec85815_6426_1_227 ec85815_6426_1_221 (ec85815_6426_1_1237 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1243 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) ec85815_6426_1_227 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_61) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_61 ec85815_6426_1_227 ec85815_6426_1_221 (ec85815_6426_1_1237 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_6426_1_227)) (Nat.mul (nat_lit 594) ec85815_6426_1_434) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_867 P C f ν ec85815_6426_1_227 ec85815_6426_1_434 (nat_lit 594) (ec85815_6426_1_1241 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1256 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_94) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν (nat_lit 1) ec85815_6426_1_94 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6176709667332)) (ec85815_6426_1_1246 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @LE.le.{0} Real Real.instLE (ec85815_6426_1_121 P) (ec85815_6426_1_68 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_580 ec85815_6426_1_478) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_957 P C f ν (ec85815_6426_1_1202 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_580 ec85815_6426_1_478) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1277 P C f ν (ec85815_6426_1_835 P)

omit hf hc in
theorem ec85815_6426_1_1279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ (nat_lit 30474239999)) ec85815_6426_1_672) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_860 P C f ν ec85815_6426_1_672 Bool.false (nat_lit 30474239999) (ec85815_6426_1_1278 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @LE.le.{0} Real Real.instLE (ec85815_6426_1_235 P) (ec85815_6426_1_48 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_477 ec85815_6426_1_571) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1215 P C f ν (ec85815_6426_1_979 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_477 ec85815_6426_1_571) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1283 P C f ν (ec85815_6426_1_841 P)

omit hf hc in
theorem ec85815_6426_1_1285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ (nat_lit 101580799)) ec85815_6426_1_666) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_860 P C f ν ec85815_6426_1_666 Bool.false (nat_lit 101580799) (ec85815_6426_1_1284 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @Eq.{1} Real (ec85815_6426_1_288 P) (ec85815_6426_1_276 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_508 ec85815_6426_1_538) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1176 P C f ν (ec85815_6426_1_1079 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_508 ec85815_6426_1_538) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1287 P C f ν (ec85815_6426_1_279 P).2

omit hf hc in
theorem ec85815_6426_1_1289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @LE.le.{0} Real Real.instLE (ec85815_6426_1_47 P) (ec85815_6426_1_73 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_556 ec85815_6426_1_486) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1052 P C f ν (ec85815_6426_1_1198 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ (nat_lit 49)) ec85815_6426_1_662) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_860 P C f ν ec85815_6426_1_662 Bool.false (nat_lit 49) (ec85815_6426_1_1288 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @Eq.{1} Real (ec85815_6426_1_296 P) (ec85815_6426_1_52 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_527 ec85815_6426_1_504) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1122 P C f ν (ec85815_6426_1_1189 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_527 ec85815_6426_1_504) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1302 P C f ν (ec85815_6426_1_503 P)

omit hf hc in
theorem ec85815_6426_1_1304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ (nat_lit 399)) ec85815_6426_1_657) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_860 P C f ν ec85815_6426_1_657 Bool.false (nat_lit 399) (ec85815_6426_1_1303 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1308 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_288 P) (ec85815_6426_1_131 P C)) (Nat.add ec85815_6426_1_509 ec85815_6426_1_510) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1175 P C f ν (ec85815_6426_1_1157 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @Eq.{1} Real (ec85815_6426_1_294 P) (ec85815_6426_1_286 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_497 ec85815_6426_1_493) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1194 P C f ν (ec85815_6426_1_1191 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_497 ec85815_6426_1_493) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1322 P C f ν (ec85815_6426_1_287 P).2

omit hf hc in
theorem ec85815_6426_1_1336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @Eq.{1} Real ec85815_6426_1_37 ec85815_6426_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_466 ec85815_6426_1_453) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1239 P C f ν (ec85815_6426_1_1227 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_466 ec85815_6426_1_453) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1336 P C f ν ec85815_6426_1_135

omit hf hc in
theorem ec85815_6426_1_1340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ (nat_lit 30474239999)) ec85815_6426_1_629) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_860 P C f ν ec85815_6426_1_629 Bool.false (nat_lit 30474239999) (ec85815_6426_1_1337 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @Eq.{1} Real (ec85815_6426_1_327 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_288 P) (ec85815_6426_1_131 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_505 ec85815_6426_1_652) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1185 P C f ν (ec85815_6426_1_1308 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_505 ec85815_6426_1_652) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1377 P C f ν ((ec85815_6426_1_310 P C).2.2.2.2.2.2.2.2.2.2.1 ((ec85815_6426_1_310 P C).1 (ec85815_6426_1_279 P).1 (ec85815_6426_1_383 P C)))

omit hf hc in
theorem ec85815_6426_1_1379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ (nat_lit 49)) ec85815_6426_1_723) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_860 P C f ν ec85815_6426_1_723 Bool.false (nat_lit 49) (ec85815_6426_1_1378 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_861 P C f ν

omit hf hc in
theorem ec85815_6426_1_1439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_860 P C f ν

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

@[reducible] noncomputable def ec82752_1634_1_577 :
    Nat :=
  ec82752_1634_1_551 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_614 :
    Nat :=
  Nat.mul (nat_lit 69) ec82752_1634_1_577

@[reducible] noncomputable def ec82752_1634_1_666 :
    Nat :=
  ec82752_1634_1_554 ec82752_1634_1_158

@[reducible] noncomputable def ec82752_1634_1_701 :
    Nat :=
  Nat.mul (nat_lit 100) ec82752_1634_1_666

@[reducible] noncomputable def ec82752_1634_1_1034 :
    Nat :=
  Nat.add ec82752_1634_1_614 ec82752_1634_1_701

@[reducible] noncomputable def ec82752_1634_1_1048 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 196607)) ec82752_1634_1_1034

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportSchedule
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec91734_2311_1_16 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


