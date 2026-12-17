-- Prove2me | Definitions.hex_e1.hex_37.Def_OAIQ844VE469
-- name    : OAIQ844VE469
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T01:02:48.656519+00:00
-- url     : https://prove2.me/theorems/e137bcf4-eaba-598a-891c-ab4644409252
-- title:
--   Definitions bundle OAIQ844VE469 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 104 declarations of OpenAI's Lean: 104 theorems.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE454`, `OAIQ844VE458` and `OAIQ844VE459` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE477` and `OAIQ844VE478`.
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
import Definitions.hex_44.hex_a8.Def_OAIQ844VE454
import Definitions.hex_1b.hex_59.Def_OAIQ844VE458
import Definitions.hex_c2.hex_f6.Def_OAIQ844VE459

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec85815_3236_1_1044 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) ec85815_3236_1_1027 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) ec85815_3236_1_1028 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_1027 ec85815_3236_1_1028) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1016 P C f m ν ec85815_3236_1_1027 ec85815_3236_1_1028

omit hf hc in
theorem ec85815_3236_1_1045 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) ec85815_3236_1_1027 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) ec85815_3236_1_1028 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_1027 ec85815_3236_1_1028) (Bool.or Bool.true t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1044 P C f m ν Bool.true

omit hf hc in
theorem ec85815_3236_1_1046 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) ec85815_3236_1_1027 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) ec85815_3236_1_1028 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_1027 ec85815_3236_1_1028) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1045 P C f m ν Bool.true

omit hf hc in
theorem ec85815_3236_1_1052 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_231 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_408) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_408 (ec85815_3236_1_231 P) (ec85815_3236_1_999 P C f m ν) (ec85815_3236_1_1033 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1053 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (ec85815_3236_1_231 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_408) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_408 (ec85815_3236_1_231 P) (ec85815_3236_1_999 P C f m ν) (ec85815_3236_1_1033 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1065 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (ec85815_3236_1_219 P) ec85815_3236_1_664 → @Eq.{1} Real (ec85815_3236_1_231 P) (ec85815_3236_1_219 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_659 ec85815_3236_1_664) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1009 P C f m ν (ec85815_3236_1_231 P) (ec85815_3236_1_219 P) ec85815_3236_1_659 ec85815_3236_1_664 (ec85815_3236_1_1052 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1078 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (ec85815_3236_1_224 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_402) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_402 (ec85815_3236_1_224 P) (ec85815_3236_1_998 P C f m ν) (ec85815_3236_1_1051 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1111 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) ec85815_3236_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_392) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_392 ec85815_3236_1_36 (ec85815_3236_1_997 P C f m ν) (ec85815_3236_1_1077 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1115 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_3236_1_231 P) (ec85815_3236_1_219 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_659 ec85815_3236_1_664) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1065 P C f m ν (ec85815_3236_1_1004 P C f m ν ec85815_3236_1_415 (ec85815_3236_1_203 P) (ec85815_3236_1_1000 P C f m ν) (ec85815_3236_1_1005 P C f m ν))

omit hf hc in
theorem ec85815_3236_1_1116 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_659 ec85815_3236_1_664) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1115 P C f m ν (ec85815_3236_1_213 P)

omit hf hc in
theorem ec85815_3236_1_1129 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_3236_1_36)) ec85815_3236_1_640 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1011 P C f m ν ec85815_3236_1_36 ec85815_3236_1_640 (ec85815_3236_1_1111 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1131 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec85815_3236_1_36) (Nat.mul (nat_lit 2) ec85815_3236_1_640) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1013 P C f m ν ec85815_3236_1_36 ec85815_3236_1_640 (nat_lit 2) (ec85815_3236_1_1111 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1152 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_94 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_381) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_381 (ec85815_3236_1_94 P) (ec85815_3236_1_994 P C f m ν) (ec85815_3236_1_1110 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1154 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (ec85815_3236_1_94 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_381) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_381 (ec85815_3236_1_94 P) (ec85815_3236_1_994 P C f m ν) (ec85815_3236_1_1110 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1157 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) ec85815_3236_1_39 ec85815_3236_1_499 → @Eq.{1} Real ec85815_3236_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_3236_1_36) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_640 ec85815_3236_1_499) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1014 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_3236_1_36) ec85815_3236_1_39 ec85815_3236_1_640 ec85815_3236_1_499 (ec85815_3236_1_1129 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1173 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec85815_3236_1_94 P))) (Nat.mul (nat_lit 3) ec85815_3236_1_633) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1015 P C f m ν (ec85815_3236_1_94 P) ec85815_3236_1_633 (nat_lit 3) (ec85815_3236_1_1152 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1174 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_3236_1_94 P)) (Nat.mul (nat_lit 2) ec85815_3236_1_630) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1013 P C f m ν (ec85815_3236_1_94 P) ec85815_3236_1_630 (nat_lit 2) (ec85815_3236_1_1154 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1177 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (ec85815_3236_1_42 P) ec85815_3236_1_504 → @LE.le.{0} Real Real.instLE (ec85815_3236_1_94 P) (ec85815_3236_1_42 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_633 ec85815_3236_1_504) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1017 P C f m ν (ec85815_3236_1_94 P) (ec85815_3236_1_42 P) ec85815_3236_1_633 ec85815_3236_1_504 (ec85815_3236_1_1152 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1196 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (ec85815_3236_1_284 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_374) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_374 (ec85815_3236_1_284 P) (ec85815_3236_1_992 P C f m ν) (ec85815_3236_1_1153 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1197 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_284 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_374) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_374 (ec85815_3236_1_284 P) (ec85815_3236_1_992 P C f m ν) (ec85815_3236_1_1153 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1201 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (ec85815_3236_1_224 P) ec85815_3236_1_652 → @Eq.{1} Real (ec85815_3236_1_224 P) (ec85815_3236_1_117 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_641 ec85815_3236_1_652) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1014 P C f m ν (ec85815_3236_1_117 P) (ec85815_3236_1_224 P) ec85815_3236_1_641 ec85815_3236_1_652 (ec85815_3236_1_1173 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1216 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_284 P))) ec85815_3236_1_627 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1011 P C f m ν (ec85815_3236_1_284 P) ec85815_3236_1_627 (ec85815_3236_1_1196 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1217 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (ec85815_3236_1_231 P) ec85815_3236_1_658 → @Eq.{1} Real (ec85815_3236_1_284 P) (ec85815_3236_1_231 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_623 ec85815_3236_1_658) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1009 P C f m ν (ec85815_3236_1_284 P) (ec85815_3236_1_231 P) ec85815_3236_1_623 ec85815_3236_1_658 (ec85815_3236_1_1197 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (ec85815_3236_1_288 P) ec85815_3236_1_596 → @Eq.{1} Real (ec85815_3236_1_288 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_284 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_627 ec85815_3236_1_596) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1014 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_284 P)) (ec85815_3236_1_288 P) ec85815_3236_1_627 ec85815_3236_1_596 (ec85815_3236_1_1216 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_3236_1_40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_350) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_350 ec85815_3236_1_40 (ec85815_3236_1_988 P C f m ν) (ec85815_3236_1_1230 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec85815_3236_1_36) ec85815_3236_1_650 → @Eq.{1} Real ec85815_3236_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec85815_3236_1_36) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_612 ec85815_3236_1_650) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1009 P C f m ν ec85815_3236_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec85815_3236_1_36) ec85815_3236_1_612 ec85815_3236_1_650 (ec85815_3236_1_1267 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_227 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_342) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_342 (ec85815_3236_1_227 P) (ec85815_3236_1_986 P C f m ν) (ec85815_3236_1_1268 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_3236_1_284 P) (ec85815_3236_1_231 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_623 ec85815_3236_1_658) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1217 P C f m ν (ec85815_3236_1_1053 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_623 ec85815_3236_1_658) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1316 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec85815_3236_1_274 P) (ec85815_3236_1_223 P) (ec85815_3236_1_533 P))

omit hf hc in
theorem ec85815_3236_1_1319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_3236_1_94 P)) ec85815_3236_1_643 → @Eq.{1} Real (ec85815_3236_1_227 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_3236_1_94 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_609 ec85815_3236_1_643) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1009 P C f m ν (ec85815_3236_1_227 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_3236_1_94 P)) ec85815_3236_1_609 ec85815_3236_1_643 (ec85815_3236_1_1299 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1331 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (ec85815_3236_1_63 ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_333) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_333 (ec85815_3236_1_63 ν) (ec85815_3236_1_983 P C f m ν) (ec85815_3236_1_1298 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_3236_1_224 P) (ec85815_3236_1_117 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_641 ec85815_3236_1_652) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1201 P C f m ν (ec85815_3236_1_1078 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_641 ec85815_3236_1_652) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1341 P C f m ν (ec85815_3236_1_162 P)

omit hf hc in
theorem ec85815_3236_1_1343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_3236_1_801) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1008 P C f m ν ec85815_3236_1_801 Bool.false (nat_lit 12799) (ec85815_3236_1_1317 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_3236_1_802) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1008 P C f m ν ec85815_3236_1_802 Bool.false (nat_lit 12799) (ec85815_3236_1_1342 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (ec85815_3236_1_288 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_309) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_309 (ec85815_3236_1_288 P) (ec85815_3236_1_974 P C f m ν) (ec85815_3236_1_1358 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (ec85815_3236_1_7 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_294) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_294 (ec85815_3236_1_7 f) (ec85815_3236_1_954 P C f m ν) (ec85815_3236_1_1409 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_7 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_294) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_294 (ec85815_3236_1_7 f) (ec85815_3236_1_954 P C f m ν) (ec85815_3236_1_1409 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_3236_1_7 f))) (Nat.mul (nat_lit 5) ec85815_3236_1_585) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1015 P C f m ν (ec85815_3236_1_7 f) ec85815_3236_1_585 (nat_lit 5) (ec85815_3236_1_1424 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_3236_1_7 f)) (Nat.mul (nat_lit 10) ec85815_3236_1_584) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1013 P C f m ν (ec85815_3236_1_7 f) ec85815_3236_1_584 (nat_lit 10) (ec85815_3236_1_1422 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real ec85815_3236_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec85815_3236_1_36) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_612 ec85815_3236_1_650) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1289 P C f m ν (ec85815_3236_1_1131 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_612 ec85815_3236_1_650) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1438 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true))

omit hf hc in
theorem ec85815_3236_1_1441 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_195 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_293) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_293 (ec85815_3236_1_195 f) (ec85815_3236_1_935 P C f m ν) (ec85815_3236_1_1423 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (ec85815_3236_1_195 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_293) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_293 (ec85815_3236_1_195 f) (ec85815_3236_1_935 P C f m ν) (ec85815_3236_1_1423 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (ec85815_3236_1_187 f) ec85815_3236_1_536 → @Eq.{1} Real (ec85815_3236_1_187 f) (ec85815_3236_1_53 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_591 ec85815_3236_1_536) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1014 P C f m ν (ec85815_3236_1_53 f) (ec85815_3236_1_187 f) ec85815_3236_1_591 ec85815_3236_1_536 (ec85815_3236_1_1434 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_3236_1_797) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1008 P C f m ν ec85815_3236_1_797 Bool.false (nat_lit 12799) (ec85815_3236_1_1439 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_195 f))) ec85815_3236_1_576 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1011 P C f m ν (ec85815_3236_1_195 f) ec85815_3236_1_576 (ec85815_3236_1_1442 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_3236_1_7 f)) ec85815_3236_1_593 → @Eq.{1} Real (ec85815_3236_1_195 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_3236_1_7 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_577 ec85815_3236_1_593) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1009 P C f m ν (ec85815_3236_1_195 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_3236_1_7 f)) ec85815_3236_1_577 ec85815_3236_1_593 (ec85815_3236_1_1441 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_218 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_287) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_287 (ec85815_3236_1_218 f) (ec85815_3236_1_931 P C f m ν) (ec85815_3236_1_1443 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (ec85815_3236_1_218 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_287) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_287 (ec85815_3236_1_218 f) (ec85815_3236_1_931 P C f m ν) (ec85815_3236_1_1443 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) ec85815_3236_1_804 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_800 ec85815_3236_1_804) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1016 P C f m ν ec85815_3236_1_800 ec85815_3236_1_804 Bool.false Bool.false (ec85815_3236_1_1454 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (ec85815_3236_1_218 f) ec85815_3236_1_574 → @Eq.{1} Real (ec85815_3236_1_218 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_195 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_576 ec85815_3236_1_574) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1014 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_195 f)) (ec85815_3236_1_218 f) ec85815_3236_1_576 ec85815_3236_1_574 (ec85815_3236_1_1455 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_3236_1_37) ec85815_3236_1_484 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_218 f) ec85815_3236_1_37)) (Nat.add ec85815_3236_1_575 ec85815_3236_1_484) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1010 P C f m ν (ec85815_3236_1_218 f) ec85815_3236_1_37 ec85815_3236_1_575 ec85815_3236_1_484 (ec85815_3236_1_1458 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (ec85815_3236_1_330 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_279) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_279 (ec85815_3236_1_330 P) (ec85815_3236_1_924 P C f m ν) (ec85815_3236_1_1460 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_3236_1_227 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_3236_1_94 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_609 ec85815_3236_1_643) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1319 P C f m ν (ec85815_3236_1_1174 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_609 ec85815_3236_1_643) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1474 P C f m ν (ec85815_3236_1_160 P).2.1

omit hf hc in
theorem ec85815_3236_1_1481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (ec85815_3236_1_101 P C) ec85815_3236_1_542 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_330 P) (ec85815_3236_1_101 P C)) (Nat.add ec85815_3236_1_571 ec85815_3236_1_542) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1012 P C f m ν (ec85815_3236_1_330 P) (ec85815_3236_1_101 P C) ec85815_3236_1_571 ec85815_3236_1_542 (ec85815_3236_1_1471 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_390 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_271) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_271 (ec85815_3236_1_390 P C) (ec85815_3236_1_917 P C f m ν) (ec85815_3236_1_1472 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_3236_1_795) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1008 P C f m ν ec85815_3236_1_795 Bool.false (nat_lit 12799) (ec85815_3236_1_1475 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_330 P) (ec85815_3236_1_101 P C)) ec85815_3236_1_747 → @Eq.{1} Real (ec85815_3236_1_390 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_330 P) (ec85815_3236_1_101 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_561 ec85815_3236_1_747) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1009 P C f m ν (ec85815_3236_1_390 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_330 P) (ec85815_3236_1_101 P C)) ec85815_3236_1_561 ec85815_3236_1_747 (ec85815_3236_1_1484 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_101 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_241) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_241 (ec85815_3236_1_101 P C) (ec85815_3236_1_869 P C f) (ec85815_3236_1_1520 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (ec85815_3236_1_101 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_241) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_241 (ec85815_3236_1_101 P C) (ec85815_3236_1_869 P C f) (ec85815_3236_1_1520 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_3236_1_288 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_284 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_627 ec85815_3236_1_596) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1242 P C f m ν (ec85815_3236_1_1386 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_627 ec85815_3236_1_596) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1534 P C f m ν (ec85815_3236_1_278 P).1

omit hf hc in
theorem ec85815_3236_1_1537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (ec85815_3236_1_187 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_229) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_229 (ec85815_3236_1_187 f) (ec85815_3236_1_857 P C f) (ec85815_3236_1_1530 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_3236_1_788) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1008 P C f m ν ec85815_3236_1_788 Bool.false (nat_lit 12799) (ec85815_3236_1_1535 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_101 P C)) ec85815_3236_1_541 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_187 f) (ec85815_3236_1_101 P C))) (Nat.add ec85815_3236_1_535 ec85815_3236_1_541) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1010 P C f m ν (ec85815_3236_1_187 f) (ec85815_3236_1_101 P C) ec85815_3236_1_535 ec85815_3236_1_541 (ec85815_3236_1_1539 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (ec85815_3236_1_262 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_222) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_222 (ec85815_3236_1_262 P C f) (ec85815_3236_1_835 P C f) (ec85815_3236_1_1538 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1545 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_262 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_222) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_222 (ec85815_3236_1_262 P C f) (ec85815_3236_1_835 P C f) (ec85815_3236_1_1538 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1547 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) ec85815_3236_1_796 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_791 ec85815_3236_1_796) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1016 P C f m ν ec85815_3236_1_791 ec85815_3236_1_796 Bool.false Bool.false (ec85815_3236_1_1541 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_3236_1_39) ec85815_3236_1_495 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_262 P C f) ec85815_3236_1_39)) (Nat.add ec85815_3236_1_526 ec85815_3236_1_495) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1010 P C f m ν (ec85815_3236_1_262 P C f) ec85815_3236_1_39 ec85815_3236_1_526 ec85815_3236_1_495 (ec85815_3236_1_1545 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1552 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) ec85815_3236_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_197) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_197 ec85815_3236_1_31 (ec85815_3236_1_820 P C f) (ec85815_3236_1_1546 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_3236_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_3236_1_422 ec85815_3236_1_197) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1004 P C f m ν ec85815_3236_1_197 ec85815_3236_1_31 (ec85815_3236_1_820 P C f) (ec85815_3236_1_1546 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_3236_1_31)) (Nat.mul (nat_lit 6) ec85815_3236_1_524) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1015 P C f m ν ec85815_3236_1_31 ec85815_3236_1_524 (nat_lit 6) (ec85815_3236_1_1553 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_3236_1_31) (Nat.mul (nat_lit 256) ec85815_3236_1_521) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1013 P C f m ν ec85815_3236_1_31 ec85815_3236_1_521 (nat_lit 256) (ec85815_3236_1_1552 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22915844) ec85815_3236_1_422 (ec85815_3236_1_1001 P C f m ν)) ec85815_3236_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_3236_1_422 ec85815_3236_1_181) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1007 P C f m ν ec85815_3236_1_181 ec85815_3236_1_35 (ec85815_3236_1_810 P C f) (ec85815_3236_1_1554 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) ec85815_3236_1_35 ec85815_3236_1_511 → @Eq.{1} Real ec85815_3236_1_35 ec85815_3236_1_70 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_527 ec85815_3236_1_511) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1014 P C f m ν ec85815_3236_1_70 ec85815_3236_1_35 ec85815_3236_1_527 ec85815_3236_1_511 (ec85815_3236_1_1560 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_800 ec85815_3236_1_804) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1463 P C f m ν (ec85815_3236_1_1343 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) ec85815_3236_1_877 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_890 ec85815_3236_1_877) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1016 P C f m ν ec85815_3236_1_890 ec85815_3236_1_877 Bool.false Bool.false (ec85815_3236_1_1603 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1641 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_3236_1_195 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_3236_1_7 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_577 ec85815_3236_1_593) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1456 P C f m ν (ec85815_3236_1_1435 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1642 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_577 ec85815_3236_1_593) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1641 P C f m ν (ec85815_3236_1_137 f).2.1

omit hf hc in
theorem ec85815_3236_1_1645 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_3236_1_775) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1008 P C f m ν ec85815_3236_1_775 Bool.false (nat_lit 12799) (ec85815_3236_1_1642 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_3236_1_218 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_3236_1_195 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_576 ec85815_3236_1_574) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1464 P C f m ν (ec85815_3236_1_1459 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1653 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_576 ec85815_3236_1_574) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1652 P C f m ν (ec85815_3236_1_190 f).1

omit hf hc in
theorem ec85815_3236_1_1654 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_3236_1_765) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1008 P C f m ν ec85815_3236_1_765 Bool.false (nat_lit 12799) (ec85815_3236_1_1653 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1667 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_3236_1_187 f) (ec85815_3236_1_53 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_591 ec85815_3236_1_536) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1450 P C f m ν (ec85815_3236_1_1537 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_591 ec85815_3236_1_536) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1667 P C f m ν (ec85815_3236_1_145 f)

omit hf hc in
theorem ec85815_3236_1_1671 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.mul (Nat.succ (nat_lit 25599)) ec85815_3236_1_756) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1008 P C f m ν ec85815_3236_1_756 Bool.false (nat_lit 25599) (ec85815_3236_1_1668 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1674 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_330 P) (ec85815_3236_1_101 P C)) (Nat.add ec85815_3236_1_571 ec85815_3236_1_542) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1481 P C f m ν (ec85815_3236_1_1532 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1675 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) ec85815_3236_1_778 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_759 ec85815_3236_1_778) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1016 P C f m ν ec85815_3236_1_759 ec85815_3236_1_778 Bool.false Bool.false (ec85815_3236_1_1671 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1688 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_791 ec85815_3236_1_796) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1547 P C f m ν (ec85815_3236_1_1487 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1698 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_187 f) (ec85815_3236_1_101 P C))) (Nat.add ec85815_3236_1_535 ec85815_3236_1_541) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1543 P C f m ν (ec85815_3236_1_1531 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1699 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_3236_1_1003 P C f m ν) (ec85815_3236_1_262 P C f) ec85815_3236_1_525 → @Eq.{1} Real (ec85815_3236_1_262 P C f) (ec85815_3236_1_246 P C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_732 ec85815_3236_1_525) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1014 P C f m ν (ec85815_3236_1_246 P C f) (ec85815_3236_1_262 P C f) ec85815_3236_1_732 ec85815_3236_1_525 (ec85815_3236_1_1698 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real ec85815_3236_1_35 ec85815_3236_1_70 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_527 ec85815_3236_1_511) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1568 P C f m ν (ec85815_3236_1_1563 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1713 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_527 ec85815_3236_1_511) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1712 P C f m ν ec85815_3236_1_102

omit hf hc in
theorem ec85815_3236_1_1717 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.mul (Nat.succ (nat_lit 102399)) ec85815_3236_1_728) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1008 P C f m ν ec85815_3236_1_728 Bool.false (nat_lit 102399) (ec85815_3236_1_1713 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1738 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_3236_1_390 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_3236_1_330 P) (ec85815_3236_1_101 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_561 ec85815_3236_1_747) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1495 P C f m ν (ec85815_3236_1_1674 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1755 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_3236_1_262 P C f) (ec85815_3236_1_246 P C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_732 ec85815_3236_1_525) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1699 P C f m ν (ec85815_3236_1_1544 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_732 ec85815_3236_1_525) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_1755 P C f m ν (ec85815_3236_1_257 P C f (ec85815_3236_1_786 P C f hf))

omit hf hc in
theorem ec85815_3236_1_1757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_3236_1_815) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_3236_1_1008 P C f m ν ec85815_3236_1_815 Bool.false (nat_lit 12799) (ec85815_3236_1_1756 P C f m ν hf)

omit hf hc in
theorem ec85815_3236_1_1761 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_759 ec85815_3236_1_778) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1675 P C f m ν (ec85815_3236_1_1645 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1765 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) ec85815_3236_1_882 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_871 ec85815_3236_1_882) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1016 P C f m ν ec85815_3236_1_871 ec85815_3236_1_882 Bool.false Bool.false (ec85815_3236_1_1761 P C f m ν)

omit hf hc in
theorem ec85815_3236_1_1789 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_3236_1_1003 P C f m ν) (Nat.add ec85815_3236_1_871 ec85815_3236_1_882) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_3236_1_1765 P C f m ν (ec85815_3236_1_1688 P C f m ν)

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
theorem ec27420_2864_1_579 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec27420_2864_1_76 ec27420_2864_1_532 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec27420_2864_1_76 ec27420_2864_1_532) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_76 d) :=
  ec27420_2864_1_134 ec27420_2864_1_532

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


