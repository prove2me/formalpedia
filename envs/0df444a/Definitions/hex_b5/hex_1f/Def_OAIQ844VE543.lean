-- Prove2me | Definitions.hex_b5.hex_1f.Def_OAIQ844VE543
-- name    : OAIQ844VE543
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T05:38:21.875792+00:00
-- url     : https://prove2.me/theorems/b51f9faf-8e48-5d96-a55b-ea5e0481a6f5
-- title:
--   Definitions bundle OAIQ844VE543 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 552 declarations of OpenAI's Lean: 229 definitions and 323 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_470`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_471`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2311_1_647`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1003`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1005`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1009`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1011`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1013`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1017`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1018`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1020`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1021`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1023`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1025`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1026`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1027`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1030`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1031`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1032`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1033`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1035`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1038`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1039`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1041`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1047`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1050`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1054`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1055`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1058`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1060`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1062`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1064`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1065`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1068`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1072`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1095`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1097`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_1099`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_3900_1_110` and 189 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CongruenceCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruenceCorrection.lean), [`EffectiveVojta_Obstruction_ElementaryTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ElementaryTransport.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_TransportSchedule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportSchedule.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE528`, `OAIQ844VE529`, `OAIQ844VE530`, `OAIQ844VE531` and `OAIQ844VE535` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE556`, `OAIQ844VE557`, `OAIQ844VE558` and `OAIQ844VE561`.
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
import Definitions.hex_5b.hex_07.Def_OAIQ844VE529
import Definitions.hex_b6.hex_8f.Def_OAIQ844VE530
import Definitions.hex_b6.hex_13.Def_OAIQ844VE531
import Definitions.hex_ed.hex_82.Def_OAIQ844VE535

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
@[reducible] noncomputable def ec85815_6426_1_501 :
    Nat → Nat :=
  Nat.add ec85815_6426_1_497

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_529 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_308

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_582 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_389

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_590 :
    Nat :=
  ec85815_6426_1_417 ec85815_6426_1_395

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_594 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_6426_1_591

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_601 :
    Nat :=
  ec85815_6426_1_416 ec85815_6426_1_408

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_634 :
    Nat :=
  ec85815_6426_1_501 ec85815_6426_1_429

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_697 :
    Nat :=
  Nat.add ec85815_6426_1_529 ec85815_6426_1_601

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_729 :
    Nat :=
  Nat.add ec85815_6426_1_594 ec85815_6426_1_634

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_730 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1549)) ec85815_6426_1_729

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_751 :
    Nat :=
  Nat.add ec85815_6426_1_697 ec85815_6426_1_582

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_770 :
    Nat :=
  Nat.add ec85815_6426_1_704 ec85815_6426_1_673

omit hf hc in
theorem ec85815_6426_1_879 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_408) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_408 ec85815_6426_1_45 (ec85815_6426_1_853 P C f ν) (ec85815_6426_1_857 P C f ν)

omit hf hc in
theorem ec85815_6426_1_905 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_295 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_395) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_395 (ec85815_6426_1_295 P) (ec85815_6426_1_850 P C f ν) (ec85815_6426_1_884 P C f ν)

omit hf hc in
theorem ec85815_6426_1_911 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_6426_1_295 P))) (Nat.mul (nat_lit 65536) ec85815_6426_1_591) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_867 P C f ν (ec85815_6426_1_295 P) ec85815_6426_1_591 (nat_lit 65536) (ec85815_6426_1_905 P C f ν)

omit hf hc in
theorem ec85815_6426_1_925 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_293 P) ec85815_6426_1_136) ec85815_6426_1_634 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_6426_1_295 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_293 P) ec85815_6426_1_136) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_594 ec85815_6426_1_634) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_865 P C f ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_6426_1_295 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_293 P) ec85815_6426_1_136) ec85815_6426_1_594 ec85815_6426_1_634 (ec85815_6426_1_911 P C f ν)

omit hf hc in
theorem ec85815_6426_1_931 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (ec85815_6426_1_384 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_6426_1_411 ec85815_6426_1_389) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_859 P C f ν ec85815_6426_1_389 (ec85815_6426_1_384 P C f) (ec85815_6426_1_844 P C f ν) (ec85815_6426_1_917 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1102 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6176709667332) ec85815_6426_1_411 (ec85815_6426_1_854 P C f ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_283 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_6426_1_411 ec85815_6426_1_308) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_855 P C f ν ec85815_6426_1_308 (ec85815_6426_1_283 P C f) (ec85815_6426_1_785 P C ν) (ec85815_6426_1_1089 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1112 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_6426_1_45) ec85815_6426_1_601 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_283 P C f) ec85815_6426_1_45)) (Nat.add ec85815_6426_1_529 ec85815_6426_1_601) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_863 P C f ν (ec85815_6426_1_283 P C f) ec85815_6426_1_45 ec85815_6426_1_529 ec85815_6426_1_601 (ec85815_6426_1_1102 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1135 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_283 P C f) ec85815_6426_1_45)) (Nat.add ec85815_6426_1_529 ec85815_6426_1_601) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1112 P C f ν (ec85815_6426_1_879 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1149 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_6426_1_856 P C f ν) (ec85815_6426_1_384 P C f) ec85815_6426_1_582 → @Eq.{1} Real (ec85815_6426_1_384 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_283 P C f) ec85815_6426_1_45) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_697 ec85815_6426_1_582) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_862 P C f ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_283 P C f) ec85815_6426_1_45) (ec85815_6426_1_384 P C f) ec85815_6426_1_697 ec85815_6426_1_582 (ec85815_6426_1_1135 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1217 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @Eq.{1} Real (ec85815_6426_1_384 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_283 P C f) ec85815_6426_1_45) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_697 ec85815_6426_1_582) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1149 P C f ν (ec85815_6426_1_931 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1218 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_697 ec85815_6426_1_582) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_6426_1_1217 P C f ν ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec85815_6426_1_377 P C f) (ec85815_6426_1_273 P C f) Bool.false (nat_lit 1) (nat_lit 2) (ec85815_6426_1_444 P C f) (@Eq.refl.{1} Bool Bool.true)).1 (ec85815_6426_1_685 P C f hf))

omit hf hc in
theorem ec85815_6426_1_1358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_6426_1_295 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_6426_1_293 P) ec85815_6426_1_136) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_594 ec85815_6426_1_634) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_925 P C f ν (ec85815_6426_1_1335 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_594 ec85815_6426_1_634) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_1358 P C f ν ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_6426_1_286 P)).2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 24) ec85815_6426_1_62 (ec85815_6426_1_338 P) (Nat.add ec85815_6426_1_138 ec85815_6426_1_218) (ec85815_6426_1_286 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_6426_1_81 ec85815_6426_1_0) (nat_lit 0) (ec85815_6426_1_368 P ec85815_6426_1_0 (ec85815_6426_1_286 P) (ec85815_6426_1_157 P) (ec85815_6426_1_364 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_6426_1_365 P)) (nat_lit 4) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_6426_1_365 P) ec85815_6426_1_138 ec85815_6426_1_218 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_6426_1_365 P) (ec85815_6426_1_52 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_6426_1_128 (nat_lit 0) (ec85815_6426_1_367 P (nat_lit 1) (ec85815_6426_1_52 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec85815_6426_1_613 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_6426_1_365 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8) ec85815_6426_1_53 (ec85815_6426_1_199 P) ec85815_6426_1_263 (ec85815_6426_1_52 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_6426_1_151 (nat_lit 0) (ec85815_6426_1_387 P) (ec85815_6426_1_258 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec85815_6426_1_349 P Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_6426_1_249 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (nat_lit 0) ec85815_6426_1_97 (ec85815_6426_1_258 P) (ec85815_6426_1_482 P) (ec85815_6426_1_307 P)) (ec85815_6426_1_655 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_6426_1_365 P) (ec85815_6426_1_296 P) (ec85815_6426_1_52 P) ec85815_6426_1_170 ec85815_6426_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_6426_1_365 P) (ec85815_6426_1_286 P) ec85815_6426_1_152 (nat_lit 5) (ec85815_6426_1_367 P ec85815_6426_1_0 (ec85815_6426_1_286 P) (ec85815_6426_1_157 P) (ec85815_6426_1_364 P))) (ec85815_6426_1_368 P (nat_lit 1) (ec85815_6426_1_52 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec85815_6426_1_613 P)) (ec85815_6426_1_503 P)))))

omit hf hc in
theorem ec85815_6426_1_1366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.mul (Nat.succ (nat_lit 1549)) ec85815_6426_1_729) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_860 P C f ν ec85815_6426_1_729 Bool.true (nat_lit 1549) (ec85815_6426_1_1361 P C f ν)

omit hf hc in
theorem ec85815_6426_1_1371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) ec85815_6426_1_770 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_6426_1_856 P C f ν) (Nat.add ec85815_6426_1_730 ec85815_6426_1_770) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (ν : Nat) ↦ ec85815_6426_1_861 P C f ν ec85815_6426_1_730 ec85815_6426_1_770 Bool.true Bool.false (ec85815_6426_1_1366 P C f ν)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruenceCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruence correction on a padded list

For small masks `x` and `y` congruent modulo `ℓ^s`, we transport each
`g * x` to `g * y` as `g` ranges over the repeated box. The matrix reduces
to the identity modulo `ℓ^b`.

Write `x⁻¹ * y` as a bounded word in elementary shifts divisible by `ℓ`,
using `ABC.Effective.Fold.Tiny.word`. Correct each shift by Hermite
interpolation and conjugate the correction by the permutation matching
the node offsets. Conjugation preserves the identity reduction. Applying
it again when composing the corrections avoids bounding prefixes of the word.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom alphabet)
open OAI.NumberTheory.ABC Decoder Transport
open scoped Pointwise
open Real (exp)
open BoxAux

attribute [local instance] s_ne_zero

variable {P : ProbeParameters} {C : Setup P}

/-! ## Batching and composition -/

/-! ## The padded list -/

section

variable {L : ℝ} (hL : span P 300 ≤ L) (A : SamplingPattern C (exp (-P.X / 5)))
include hL

omit hL in
theorem ec47247_3900_1_8 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_54

omit hL in
@[reducible] noncomputable def ec47247_3900_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_54

omit hL in
@[reducible] noncomputable def ec47247_3900_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_58

omit hL in
@[reducible] noncomputable def ec47247_3900_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_58

omit hL in
@[reducible] noncomputable def ec47247_3900_1_101 :
    Nat :=
  ec47247_3900_1_85 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_110 :
    Nat :=
  ec47247_3900_1_82 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_111 :
    Nat :=
  ec47247_3900_1_89 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_112 :
    Nat :=
  ec47247_3900_1_94 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_146 :
    Nat :=
  Nat.add ec47247_3900_1_111 (nat_lit 0)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_167 :
    Nat :=
  ec47247_3900_1_82 ec47247_3900_1_4

omit hL in
@[reducible] noncomputable def ec47247_3900_1_175 :
    Nat :=
  ec47247_3900_1_89 ec47247_3900_1_10

omit hL in
@[reducible] noncomputable def ec47247_3900_1_179 :
    Nat :=
  ec47247_3900_1_85 ec47247_3900_1_4

omit hL in
@[reducible] noncomputable def ec47247_3900_1_202 :
    Nat :=
  Nat.mul (nat_lit 5) ec47247_3900_1_175

omit hL in
@[reducible] noncomputable def ec47247_3900_1_227 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_3900_1_167

omit hL in
@[reducible] noncomputable def ec47247_3900_1_293 :
    Nat :=
  Nat.add ec47247_3900_1_101 ec47247_3900_1_179

omit hL in
@[reducible] noncomputable def ec47247_3900_1_309 :
    Nat :=
  Nat.add ec47247_3900_1_202 ec47247_3900_1_112

omit hL in
theorem ec47247_3900_1_353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec47247_3900_1_54 (ec47247_3900_1_299 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec47247_3900_1_54 (ec47247_3900_1_299 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_54 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec47247_3900_1_54 (ec47247_3900_1_299 P)

omit hL in
theorem ec47247_3900_1_354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec47247_3900_1_54 (ec47247_3900_1_299 P) ec47247_3900_1_54 (ec47247_3900_1_299 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec47247_3900_1_54 (ec47247_3900_1_299 P)

omit hL in
theorem ec47247_3900_1_355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec47247_3900_1_54 (ec47247_3900_1_299 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec47247_3900_1_54 (ec47247_3900_1_299 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_54 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec47247_3900_1_54 (ec47247_3900_1_299 P)

omit hL in
theorem ec47247_3900_1_365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_356 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_3900_1_356 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_390 :
    Nat :=
  Nat.add ec47247_3900_1_227 ec47247_3900_1_293

omit hL in
theorem ec47247_3900_1_427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_3900_1_422 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_3900_1_422 P))) (ec47247_3900_1_422 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_3900_1_422 P)

omit hL in
theorem ec47247_3900_1_513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_430 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_3900_1_430 P) ec47247_3900_1_67)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_3900_1_430 P) ec47247_3900_1_67)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec47247_3900_1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_3900_1_430 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_3900_1_430 P) → @LE.le.{0} Real Real.instLE (ec47247_3900_1_430 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_3900_1_430 P) ec47247_3900_1_67) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec47247_3900_1_430 P) ec47247_3900_1_67 (@Eq.refl.{1} Bool Bool.true)).2

omit hL in
theorem ec47247_3900_1_570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_356 P) ec47247_3900_1_227 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_356 P) ec47247_3900_1_293 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_356 P) (Nat.add ec47247_3900_1_227 ec47247_3900_1_293) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_3900_1_356 P) ec47247_3900_1_227 ec47247_3900_1_293

omit hL in
theorem ec47247_3900_1_591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_3900_1_58 (ec47247_3900_1_554 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec47247_3900_1_58 (ec47247_3900_1_554 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_58 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24) ec47247_3900_1_58 (ec47247_3900_1_554 P)

omit hL in
theorem ec47247_3900_1_593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_3900_1_58 (ec47247_3900_1_554 P) ec47247_3900_1_58 (ec47247_3900_1_554 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24) ec47247_3900_1_58 (ec47247_3900_1_554 P)

omit hL in
theorem ec47247_3900_1_597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_3900_1_58 (ec47247_3900_1_554 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec47247_3900_1_58 (ec47247_3900_1_554 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_58 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24) ec47247_3900_1_58 (ec47247_3900_1_554 P)

omit hL in
theorem ec47247_3900_1_598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_3900_1_63 P) ec47247_3900_1_337) (ec47247_3900_1_63 P) Bool.false (nat_lit 1) (nat_lit 5) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec47247_3900_1_63 P) ec47247_3900_1_337 Bool.false (nat_lit 1) (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec47247_3900_1_301 Bool.false (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 5)))

omit hL in
theorem ec47247_3900_1_650 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec47247_3900_1_54 (ec47247_3900_1_299 P) ec47247_3900_1_4 (ec47247_3900_1_186 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec47247_3900_1_54 (ec47247_3900_1_299 P) ec47247_3900_1_4 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_3900_1_186 P) (ec47247_3900_1_354 P)

omit hL in
theorem ec47247_3900_1_657 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec47247_3900_1_54 (ec47247_3900_1_299 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_54 ec47247_3900_1_4) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_353 P ec47247_3900_1_4 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_3900_1_186 P) (ec47247_3900_1_354 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_688 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687

omit hL in
@[reducible] noncomputable def ec47247_3900_1_689 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687

omit hL in
@[reducible] noncomputable def ec47247_3900_1_693 :
    Nat :=
  ec47247_3900_1_689 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_696 :
    Nat :=
  ec47247_3900_1_688 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_700 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_3900_1_693

omit hL in
@[reducible] noncomputable def ec47247_3900_1_701 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec47247_3900_1_693

omit hL in
@[reducible] noncomputable def ec47247_3900_1_703 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_0

omit hL in
@[reducible] noncomputable def ec47247_3900_1_705 :
    Nat :=
  Nat.mul (nat_lit 69) ec47247_3900_1_696

omit hL in
@[reducible] noncomputable def ec47247_3900_1_706 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_0

omit hL in
@[reducible] noncomputable def ec47247_3900_1_708 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_3900_1_703

omit hL in
@[reducible] noncomputable def ec47247_3900_1_711 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_69

omit hL in
@[reducible] noncomputable def ec47247_3900_1_712 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_69

omit hL in
@[reducible] noncomputable def ec47247_3900_1_715 :
    Nat :=
  Nat.mul (nat_lit 594) ec47247_3900_1_706

omit hL in
@[reducible] noncomputable def ec47247_3900_1_717 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 21383784709092748543)) ec47247_3900_1_700

omit hL in
@[reducible] noncomputable def ec47247_3900_1_719 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_114

omit hL in
@[reducible] noncomputable def ec47247_3900_1_721 :
    Nat :=
  Nat.mul (nat_lit 300) ec47247_3900_1_712

omit hL in
@[reducible] noncomputable def ec47247_3900_1_722 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_114

omit hL in
@[reducible] noncomputable def ec47247_3900_1_723 :
    Nat :=
  Nat.mul (nat_lit 10000) ec47247_3900_1_711

omit hL in
@[reducible] noncomputable def ec47247_3900_1_725 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_181

omit hL in
@[reducible] noncomputable def ec47247_3900_1_727 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_181

omit hL in
@[reducible] noncomputable def ec47247_3900_1_729 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_226

omit hL in
@[reducible] noncomputable def ec47247_3900_1_730 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_226

omit hL in
@[reducible] noncomputable def ec47247_3900_1_733 :
    Nat :=
  Nat.mul (nat_lit 300) ec47247_3900_1_727

omit hL in
@[reducible] noncomputable def ec47247_3900_1_734 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_243

omit hL in
@[reducible] noncomputable def ec47247_3900_1_736 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_243

omit hL in
@[reducible] noncomputable def ec47247_3900_1_737 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_284

omit hL in
@[reducible] noncomputable def ec47247_3900_1_738 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_284

omit hL in
@[reducible] noncomputable def ec47247_3900_1_740 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_298

omit hL in
@[reducible] noncomputable def ec47247_3900_1_741 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_298

omit hL in
@[reducible] noncomputable def ec47247_3900_1_744 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_316

omit hL in
@[reducible] noncomputable def ec47247_3900_1_745 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_316

omit hL in
@[reducible] noncomputable def ec47247_3900_1_748 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_332

omit hL in
@[reducible] noncomputable def ec47247_3900_1_749 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_332

omit hL in
@[reducible] noncomputable def ec47247_3900_1_752 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_343

omit hL in
@[reducible] noncomputable def ec47247_3900_1_753 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_343

omit hL in
theorem ec47247_3900_1_759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec47247_3900_1_54 (ec47247_3900_1_299 P)) (ec47247_3900_1_63 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_54 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_3900_1_353 P (nat_lit 1) (ec47247_3900_1_63 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec47247_3900_1_650 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_760 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_360

omit hL in
@[reducible] noncomputable def ec47247_3900_1_767 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_360

omit hL in
@[reducible] noncomputable def ec47247_3900_1_768 :
    Nat :=
  Nat.mul (nat_lit 4) ec47247_3900_1_752

omit hL in
@[reducible] noncomputable def ec47247_3900_1_771 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_376

omit hL in
@[reducible] noncomputable def ec47247_3900_1_772 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_376

omit hL in
@[reducible] noncomputable def ec47247_3900_1_774 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_388

omit hL in
theorem ec47247_3900_1_775 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 4) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec47247_3900_1_432 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec47247_3900_1_63 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec47247_3900_1_432 P) (ec47247_3900_1_63 P) Bool.false (nat_lit 1) (nat_lit 4) (ec47247_3900_1_598 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_776 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_388

omit hL in
@[reducible] noncomputable def ec47247_3900_1_781 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_402

omit hL in
@[reducible] noncomputable def ec47247_3900_1_782 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_402

omit hL in
@[reducible] noncomputable def ec47247_3900_1_784 :
    Nat → Nat :=
  Nat.add ec47247_3900_1_782

omit hL in
@[reducible] noncomputable def ec47247_3900_1_785 :
    Nat :=
  Nat.mul (nat_lit 5) ec47247_3900_1_781

omit hL in
@[reducible] noncomputable def ec47247_3900_1_786 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_420

omit hL in
@[reducible] noncomputable def ec47247_3900_1_787 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_420

omit hL in
@[reducible] noncomputable def ec47247_3900_1_790 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_437

omit hL in
@[reducible] noncomputable def ec47247_3900_1_791 :
    Nat :=
  Nat.mul (nat_lit 2) ec47247_3900_1_786

omit hL in
@[reducible] noncomputable def ec47247_3900_1_792 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_437

omit hL in
@[reducible] noncomputable def ec47247_3900_1_794 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_460

omit hL in
@[reducible] noncomputable def ec47247_3900_1_796 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_460

omit hL in
@[reducible] noncomputable def ec47247_3900_1_800 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_470

omit hL in
@[reducible] noncomputable def ec47247_3900_1_801 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_470

omit hL in
@[reducible] noncomputable def ec47247_3900_1_804 :
    Nat :=
  Nat.mul (nat_lit 65536) ec47247_3900_1_800

omit hL in
@[reducible] noncomputable def ec47247_3900_1_805 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_485

omit hL in
@[reducible] noncomputable def ec47247_3900_1_806 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_485

omit hL in
@[reducible] noncomputable def ec47247_3900_1_810 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_493

omit hL in
@[reducible] noncomputable def ec47247_3900_1_813 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_493

omit hL in
@[reducible] noncomputable def ec47247_3900_1_817 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_517

omit hL in
@[reducible] noncomputable def ec47247_3900_1_818 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_517

omit hL in
@[reducible] noncomputable def ec47247_3900_1_820 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_533

omit hL in
@[reducible] noncomputable def ec47247_3900_1_821 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_533

omit hL in
@[reducible] noncomputable def ec47247_3900_1_824 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_544

omit hL in
@[reducible] noncomputable def ec47247_3900_1_825 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_544

omit hL in
@[reducible] noncomputable def ec47247_3900_1_828 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_3900_1_825

omit hL in
@[reducible] noncomputable def ec47247_3900_1_829 :
    Nat :=
  Nat.mul (nat_lit 3) ec47247_3900_1_824

omit hL in
@[reducible] noncomputable def ec47247_3900_1_831 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_556

omit hL in
@[reducible] noncomputable def ec47247_3900_1_832 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_556

omit hL in
@[reducible] noncomputable def ec47247_3900_1_836 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_567

omit hL in
@[reducible] noncomputable def ec47247_3900_1_837 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_567

omit hL in
@[reducible] noncomputable def ec47247_3900_1_842 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_584

omit hL in
@[reducible] noncomputable def ec47247_3900_1_843 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_584

omit hL in
@[reducible] noncomputable def ec47247_3900_1_846 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_610

omit hL in
@[reducible] noncomputable def ec47247_3900_1_847 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_610

omit hL in
@[reducible] noncomputable def ec47247_3900_1_849 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_629

omit hL in
@[reducible] noncomputable def ec47247_3900_1_851 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_629

omit hL in
@[reducible] noncomputable def ec47247_3900_1_853 :
    Nat :=
  Nat.mul (nat_lit 65536) ec47247_3900_1_849

omit hL in
@[reducible] noncomputable def ec47247_3900_1_854 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_642

omit hL in
@[reducible] noncomputable def ec47247_3900_1_858 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_642

omit hL in
@[reducible] noncomputable def ec47247_3900_1_859 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_655

omit hL in
@[reducible] noncomputable def ec47247_3900_1_860 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_655

omit hL in
@[reducible] noncomputable def ec47247_3900_1_864 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_662

omit hL in
@[reducible] noncomputable def ec47247_3900_1_866 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_662

omit hL in
@[reducible] noncomputable def ec47247_3900_1_869 :
    Nat :=
  ec47247_3900_1_688 ec47247_3900_1_673

omit hL in
@[reducible] noncomputable def ec47247_3900_1_870 :
    Nat :=
  ec47247_3900_1_689 ec47247_3900_1_673

omit hL in
@[reducible] noncomputable def ec47247_3900_1_873 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_3900_1_870

omit hL in
@[reducible] noncomputable def ec47247_3900_1_876 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_3900_1_869

omit hL in
@[reducible] noncomputable def ec47247_3900_1_887 :
    Nat :=
  Nat.add ec47247_3900_1_705 ec47247_3900_1_708

omit hL in
@[reducible] noncomputable def ec47247_3900_1_890 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 311117493832632575)) ec47247_3900_1_887

omit hL in
@[reducible] noncomputable def ec47247_3900_1_896 :
    Nat :=
  Nat.add ec47247_3900_1_733 ec47247_3900_1_719

omit hL in
theorem ec47247_3900_1_897 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_3900_1_58 (ec47247_3900_1_554 P) ec47247_3900_1_10 (ec47247_3900_1_189 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24) ec47247_3900_1_58 (ec47247_3900_1_554 P) ec47247_3900_1_10 (ec47247_3900_1_432 P) (ec47247_3900_1_189 P) (ec47247_3900_1_593 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_900 :
    Nat :=
  Nat.add ec47247_3900_1_723 ec47247_3900_1_734

omit hL in
@[reducible] noncomputable def ec47247_3900_1_901 :
    Nat :=
  ec47247_3900_1_27 ec47247_3900_1_896

omit hL in
@[reducible] noncomputable def ec47247_3900_1_902 :
    Nat :=
  ec47247_3900_1_26 ec47247_3900_1_900

omit hL in
@[reducible] noncomputable def ec47247_3900_1_903 :
    Nat :=
  Nat.add ec47247_3900_1_736 ec47247_3900_1_730

omit hL in
@[reducible] noncomputable def ec47247_3900_1_908 :
    Nat :=
  ec47247_3900_1_26 ec47247_3900_1_903

omit hL in
@[reducible] noncomputable def ec47247_3900_1_911 :
    Nat :=
  Nat.add ec47247_3900_1_729 ec47247_3900_1_744

omit hL in
@[reducible] noncomputable def ec47247_3900_1_912 :
    Nat :=
  ec47247_3900_1_26 ec47247_3900_1_911

omit hL in
@[reducible] noncomputable def ec47247_3900_1_913 :
    Nat :=
  ec47247_3900_1_784 ec47247_3900_1_701

omit hL in
@[reducible] noncomputable def ec47247_3900_1_916 :
    Nat :=
  Nat.add ec47247_3900_1_740 ec47247_3900_1_745

omit hL in
@[reducible] noncomputable def ec47247_3900_1_917 :
    Nat :=
  Nat.add ec47247_3900_1_721 ec47247_3900_1_774

omit hL in
@[reducible] noncomputable def ec47247_3900_1_919 :
    Nat :=
  ec47247_3900_1_26 ec47247_3900_1_917

omit hL in
@[reducible] noncomputable def ec47247_3900_1_923 :
    Nat :=
  Nat.add ec47247_3900_1_712 ec47247_3900_1_792

omit hL in
@[reducible] noncomputable def ec47247_3900_1_924 :
    Nat :=
  Nat.add ec47247_3900_1_796 ec47247_3900_1_701

omit hL in
@[reducible] noncomputable def ec47247_3900_1_926 :
    Nat :=
  ec47247_3900_1_3 ec47247_3900_1_923

omit hL in
@[reducible] noncomputable def ec47247_3900_1_928 :
    Nat :=
  Nat.add ec47247_3900_1_776 ec47247_3900_1_741

omit hL in
@[reducible] noncomputable def ec47247_3900_1_929 :
    Nat :=
  Nat.add ec47247_3900_1_768 ec47247_3900_1_748

omit hL in
@[reducible] noncomputable def ec47247_3900_1_931 :
    Nat :=
  Nat.add ec47247_3900_1_749 ec47247_3900_1_760

omit hL in
@[reducible] noncomputable def ec47247_3900_1_933 :
    Nat :=
  ec47247_3900_1_29 ec47247_3900_1_931

omit hL in
@[reducible] noncomputable def ec47247_3900_1_934 :
    Nat :=
  ec47247_3900_1_29 ec47247_3900_1_929

omit hL in
@[reducible] noncomputable def ec47247_3900_1_935 :
    Nat :=
  ec47247_3900_1_26 ec47247_3900_1_928

omit hL in
@[reducible] noncomputable def ec47247_3900_1_936 :
    Nat :=
  Nat.add ec47247_3900_1_722 ec47247_3900_1_813

omit hL in
@[reducible] noncomputable def ec47247_3900_1_937 :
    Nat :=
  Nat.add ec47247_3900_1_706 ec47247_3900_1_824

omit hL in
@[reducible] noncomputable def ec47247_3900_1_938 :
    Nat :=
  Nat.add ec47247_3900_1_767 ec47247_3900_1_772

omit hL in
@[reducible] noncomputable def ec47247_3900_1_939 :
    Nat :=
  ec47247_3900_1_27 ec47247_3900_1_936

omit hL in
@[reducible] noncomputable def ec47247_3900_1_941 :
    Nat :=
  ec47247_3900_1_784 ec47247_3900_1_753

omit hL in
@[reducible] noncomputable def ec47247_3900_1_942 :
    Nat :=
  ec47247_3900_1_29 ec47247_3900_1_938

omit hL in
@[reducible] noncomputable def ec47247_3900_1_943 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9373766099912294399)) ec47247_3900_1_937

omit hL in
@[reducible] noncomputable def ec47247_3900_1_945 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 199)) ec47247_3900_1_941

omit hL in
@[reducible] noncomputable def ec47247_3900_1_946 :
    Nat :=
  Nat.add ec47247_3900_1_738 ec47247_3900_1_818

omit hL in
@[reducible] noncomputable def ec47247_3900_1_947 :
    Nat :=
  Nat.add ec47247_3900_1_771 ec47247_3900_1_787

omit hL in
@[reducible] noncomputable def ec47247_3900_1_948 :
    Nat :=
  Nat.add ec47247_3900_1_837 ec47247_3900_1_725

omit hL in
@[reducible] noncomputable def ec47247_3900_1_949 :
    Nat :=
  ec47247_3900_1_26 ec47247_3900_1_946

omit hL in
@[reducible] noncomputable def ec47247_3900_1_950 :
    Nat :=
  ec47247_3900_1_29 ec47247_3900_1_947

omit hL in
@[reducible] noncomputable def ec47247_3900_1_951 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1562294349987839999)) ec47247_3900_1_948

omit hL in
@[reducible] noncomputable def ec47247_3900_1_952 :
    Nat :=
  Nat.add ec47247_3900_1_790 ec47247_3900_1_785

omit hL in
theorem ec47247_3900_1_953 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_356 P) (Nat.add ec47247_3900_1_101 ec47247_3900_1_179) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_3900_1_356 P) (ec47247_3900_1_63 P) (ec47247_3900_1_18 P) ec47247_3900_1_101 ec47247_3900_1_179 (ec47247_3900_1_355 P (nat_lit 1) (ec47247_3900_1_63 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec47247_3900_1_650 P)) (ec47247_3900_1_355 P ec47247_3900_1_4 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_3900_1_186 P) (ec47247_3900_1_354 P)) (ec47247_3900_1_8 P)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_954 :
    Nat :=
  ec47247_3900_1_3 ec47247_3900_1_952

omit hL in
@[reducible] noncomputable def ec47247_3900_1_955 :
    Nat :=
  Nat.add ec47247_3900_1_794 ec47247_3900_1_791

omit hL in
@[reducible] noncomputable def ec47247_3900_1_956 :
    Nat :=
  Nat.add ec47247_3900_1_715 ec47247_3900_1_873

omit hL in
@[reducible] noncomputable def ec47247_3900_1_957 :
    Nat :=
  ec47247_3900_1_32 ec47247_3900_1_955

omit hL in
@[reducible] noncomputable def ec47247_3900_1_959 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 36595931453452799)) ec47247_3900_1_956

omit hL in
@[reducible] noncomputable def ec47247_3900_1_962 :
    Nat :=
  Nat.add ec47247_3900_1_810 ec47247_3900_1_806

omit hL in
@[reducible] noncomputable def ec47247_3900_1_964 :
    Nat :=
  ec47247_3900_1_27 ec47247_3900_1_962

omit hL in
@[reducible] noncomputable def ec47247_3900_1_966 :
    Nat :=
  Nat.add ec47247_3900_1_817 ec47247_3900_1_820

omit hL in
@[reducible] noncomputable def ec47247_3900_1_971 :
    Nat :=
  Nat.add ec47247_3900_1_832 ec47247_3900_1_821

omit hL in
@[reducible] noncomputable def ec47247_3900_1_973 :
    Nat :=
  ec47247_3900_1_26 ec47247_3900_1_971

omit hL in
@[reducible] noncomputable def ec47247_3900_1_975 :
    Nat :=
  Nat.add ec47247_3900_1_805 ec47247_3900_1_860

omit hL in
@[reducible] noncomputable def ec47247_3900_1_976 :
    Nat :=
  Nat.add ec47247_3900_1_843 ec47247_3900_1_829

omit hL in
@[reducible] noncomputable def ec47247_3900_1_977 :
    Nat :=
  Nat.add ec47247_3900_1_836 ec47247_3900_1_842

omit hL in
@[reducible] noncomputable def ec47247_3900_1_978 :
    Nat :=
  ec47247_3900_1_26 ec47247_3900_1_976

omit hL in
@[reducible] noncomputable def ec47247_3900_1_979 :
    Nat :=
  Nat.add ec47247_3900_1_846 ec47247_3900_1_836

omit hL in
@[reducible] noncomputable def ec47247_3900_1_983 :
    Nat :=
  ec47247_3900_1_2 ec47247_3900_1_979

omit hL in
@[reducible] noncomputable def ec47247_3900_1_984 :
    Nat :=
  Nat.add ec47247_3900_1_828 ec47247_3900_1_864

omit hL in
@[reducible] noncomputable def ec47247_3900_1_986 :
    Nat :=
  Nat.add ec47247_3900_1_858 ec47247_3900_1_847

omit hL in
@[reducible] noncomputable def ec47247_3900_1_988 :
    Nat :=
  ec47247_3900_1_2 ec47247_3900_1_986

omit hL in
@[reducible] noncomputable def ec47247_3900_1_990 :
    Nat :=
  Nat.add ec47247_3900_1_916 ec47247_3900_1_737

omit hL in
@[reducible] noncomputable def ec47247_3900_1_991 :
    Nat :=
  ec47247_3900_1_26 ec47247_3900_1_990

omit hL in
@[reducible] noncomputable def ec47247_3900_1_992 :
    Nat :=
  Nat.add ec47247_3900_1_933 ec47247_3900_1_717

omit hL in
@[reducible] noncomputable def ec47247_3900_1_994 :
    Nat :=
  Nat.add ec47247_3900_1_870 ec47247_3900_1_859

omit hL in
@[reducible] noncomputable def ec47247_3900_1_996 :
    Nat :=
  ec47247_3900_1_27 ec47247_3900_1_994

omit hL in
@[reducible] noncomputable def ec47247_3900_1_997 :
    Nat :=
  Nat.add ec47247_3900_1_876 ec47247_3900_1_866

omit hL in
@[reducible] noncomputable def ec47247_3900_1_998 :
    Nat :=
  ec47247_3900_1_2 ec47247_3900_1_997

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1003 :
    Nat :=
  Nat.add ec47247_3900_1_804 ec47247_3900_1_924

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1005 :
    Nat :=
  ec47247_3900_1_32 ec47247_3900_1_1003

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1009 :
    Nat :=
  Nat.add ec47247_3900_1_853 ec47247_3900_1_913

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1011 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 79462399799)) ec47247_3900_1_1009

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1013 :
    Nat :=
  Nat.add ec47247_3900_1_890 ec47247_3900_1_901

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1017 :
    Nat :=
  Nat.add ec47247_3900_1_966 ec47247_3900_1_801

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1018 :
    Nat :=
  ec47247_3900_1_26 ec47247_3900_1_1017

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1020 :
    Nat :=
  Nat.add ec47247_3900_1_908 ec47247_3900_1_934

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1021 :
    Nat :=
  Nat.add ec47247_3900_1_942 ec47247_3900_1_902

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1023 :
    Nat :=
  Nat.add ec47247_3900_1_831 ec47247_3900_1_977

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1025 :
    Nat :=
  ec47247_3900_1_26 ec47247_3900_1_1023

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1026 :
    Nat :=
  Nat.add ec47247_3900_1_975 ec47247_3900_1_851

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1027 :
    Nat :=
  ec47247_3900_1_27 ec47247_3900_1_1026

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1030 :
    Nat :=
  Nat.add ec47247_3900_1_950 ec47247_3900_1_919

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1031 :
    Nat :=
  Nat.add ec47247_3900_1_984 ec47247_3900_1_854

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1032 :
    Nat :=
  Nat.add ec47247_3900_1_935 ec47247_3900_1_945

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1033 :
    Nat :=
  ec47247_3900_1_2 ec47247_3900_1_1031

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1035 :
    Nat :=
  Nat.add ec47247_3900_1_939 ec47247_3900_1_949

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1038 :
    Nat :=
  Nat.add ec47247_3900_1_983 ec47247_3900_1_912

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1039 :
    Nat :=
  Nat.add ec47247_3900_1_954 ec47247_3900_1_957

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1041 :
    Nat :=
  Nat.add ec47247_3900_1_943 ec47247_3900_1_978

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1047 :
    Nat :=
  Nat.add ec47247_3900_1_964 ec47247_3900_1_973

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1050 :
    Nat :=
  Nat.add ec47247_3900_1_996 ec47247_3900_1_998

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1054 :
    Nat :=
  Nat.add ec47247_3900_1_951 ec47247_3900_1_1025

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1055 :
    Nat :=
  Nat.add ec47247_3900_1_992 ec47247_3900_1_1013

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1058 :
    Nat :=
  Nat.add ec47247_3900_1_1018 ec47247_3900_1_1005

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1060 :
    Nat :=
  Nat.add ec47247_3900_1_991 ec47247_3900_1_1027

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1062 :
    Nat :=
  Nat.add ec47247_3900_1_959 ec47247_3900_1_1038

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1064 :
    Nat :=
  Nat.add ec47247_3900_1_988 ec47247_3900_1_1033

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1065 :
    Nat :=
  Nat.add ec47247_3900_1_926 ec47247_3900_1_1047

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1068 :
    Nat :=
  Nat.add ec47247_3900_1_1020 ec47247_3900_1_1021

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1072 :
    Nat :=
  Nat.add ec47247_3900_1_1032 ec47247_3900_1_1030

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1095 :
    Nat :=
  Nat.add ec47247_3900_1_1011 ec47247_3900_1_1058

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1097 :
    Nat :=
  Nat.add ec47247_3900_1_1054 ec47247_3900_1_1035

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1099 :
    Nat :=
  Nat.add ec47247_3900_1_1039 ec47247_3900_1_1065

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1101 :
    Nat :=
  Nat.add ec47247_3900_1_1041 ec47247_3900_1_1064

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1105 :
    Nat :=
  Nat.add ec47247_3900_1_1050 ec47247_3900_1_1062

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1109 :
    Nat :=
  Nat.add ec47247_3900_1_1055 ec47247_3900_1_1068

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1121 :
    Nat :=
  Nat.add ec47247_3900_1_1060 ec47247_3900_1_1095

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1125 :
    Nat :=
  Nat.add ec47247_3900_1_1072 ec47247_3900_1_1099

omit hL in
theorem ec47247_3900_1_1129 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)

omit hL in
theorem ec47247_3900_1_1130 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)

omit hL in
theorem ec47247_3900_1_1131 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)

omit hL in
theorem ec47247_3900_1_1132 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316655595033627904676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316655595033627904676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316655595033627904676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)

omit hL in
theorem ec47247_3900_1_1134 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_3900_1_1133 P L)

omit hL in
theorem ec47247_3900_1_1135 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_3900_1_1133 P L)

omit hL in
theorem ec47247_3900_1_1136 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_3900_1_1133 P L)

omit hL in
theorem ec47247_3900_1_1137 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_3900_1_1133 P L)

omit hL in
theorem ec47247_3900_1_1138 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_3900_1_1133 P L)

omit hL in
theorem ec47247_3900_1_1139 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_3900_1_1133 P L)

omit hL in
theorem ec47247_3900_1_1140 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_3900_1_1133 P L)

omit hL in
theorem ec47247_3900_1_1141 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_3900_1_1133 P L)

omit hL in
theorem ec47247_3900_1_1142 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_3900_1_1133 P L)

omit hL in
theorem ec47247_3900_1_1143 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_3900_1_1133 P L)

omit hL in
theorem ec47247_3900_1_1144 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec47247_3900_1_1133 P L)

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1145 :
    Nat :=
  Nat.add ec47247_3900_1_1101 ec47247_3900_1_1105

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1146 :
    Nat :=
  Nat.add ec47247_3900_1_1097 ec47247_3900_1_1121

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1150 :
    Nat :=
  Nat.add ec47247_3900_1_1109 ec47247_3900_1_1125

omit hL in
@[reducible] noncomputable def ec47247_3900_1_1152 :
    Nat :=
  Nat.add ec47247_3900_1_1145 ec47247_3900_1_1146

omit hL in
theorem ec47247_3900_1_1154 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) ec47247_3900_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_673) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_673 ec47247_3900_1_40 (ec47247_3900_1_1127 P L) (ec47247_3900_1_1130 P L)

omit hL in
theorem ec47247_3900_1_1155 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_673 (ec47247_3900_1_1127 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_673 ec47247_3900_1_40 (ec47247_3900_1_1127 P L) (ec47247_3900_1_1130 P L)

omit hL in
theorem ec47247_3900_1_1159 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (Nat.add ec47247_3900_1_1150 ec47247_3900_1_1152) Bool.true → @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 316655595033627904676) ec47247_3900_1_687 (Nat.add ec47247_3900_1_1150 ec47247_3900_1_1152)) Bool.true → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) (Nat.add ec47247_3900_1_1150 ec47247_3900_1_1152)

omit hL in
theorem ec47247_3900_1_1160 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1150 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1152 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1150 ec47247_3900_1_1152) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_1150 ec47247_3900_1_1152

omit hL in
theorem ec47247_3900_1_1161 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1150 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1152 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1150 ec47247_3900_1_1152) (Bool.or Bool.true t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1160 P L Bool.true

omit hL in
theorem ec47247_3900_1_1162 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1150 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1152 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1150 ec47247_3900_1_1152) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1161 P L Bool.true

omit hL in
theorem ec47247_3900_1_1164 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) ec47247_3900_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_662) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_662 ec47247_3900_1_39 (ec47247_3900_1_1126 P L) (ec47247_3900_1_1155 P L)

omit hL in
theorem ec47247_3900_1_1165 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_662 (ec47247_3900_1_1126 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_662 ec47247_3900_1_39 (ec47247_3900_1_1126 P L) (ec47247_3900_1_1155 P L)

omit hL in
theorem ec47247_3900_1_1166 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3900_1_39) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_662) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_662 ec47247_3900_1_39 (ec47247_3900_1_1126 P L) (ec47247_3900_1_1155 P L)

omit hL in
theorem ec47247_3900_1_1170 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) ec47247_3900_1_43 ec47247_3900_1_859 → @Eq.{1} Real ec47247_3900_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3900_1_40) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_870 ec47247_3900_1_859) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1138 P L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3900_1_40) ec47247_3900_1_43 ec47247_3900_1_870 ec47247_3900_1_859 (ec47247_3900_1_1144 P L ec47247_3900_1_40 ec47247_3900_1_870 (ec47247_3900_1_1154 P L))

omit hL in
theorem ec47247_3900_1_1171 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) ec47247_3900_1_39 ec47247_3900_1_866 → @Eq.{1} Real ec47247_3900_1_39 ec47247_3900_1_77 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_876 ec47247_3900_1_866) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1138 P L ec47247_3900_1_77 ec47247_3900_1_39 ec47247_3900_1_876 ec47247_3900_1_866 (ec47247_3900_1_1142 P L ec47247_3900_1_40 ec47247_3900_1_869 (nat_lit 6) (ec47247_3900_1_1132 P L ec47247_3900_1_673 ec47247_3900_1_40 (ec47247_3900_1_1127 P L) (ec47247_3900_1_1130 P L)))

omit hL in
theorem ec47247_3900_1_1191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_655 (ec47247_3900_1_1124 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_655 ec47247_3900_1_43 (ec47247_3900_1_1124 P L) (ec47247_3900_1_1165 P L)

omit hL in
theorem ec47247_3900_1_1192 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) ec47247_3900_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_655) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_655 ec47247_3900_1_43 (ec47247_3900_1_1124 P L) (ec47247_3900_1_1165 P L)

omit hL in
theorem ec47247_3900_1_1193 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3900_1_43) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_655) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_655 ec47247_3900_1_43 (ec47247_3900_1_1124 P L) (ec47247_3900_1_1165 P L)

omit hL in
theorem ec47247_3900_1_1219 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) ec47247_3900_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_642) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_642 ec47247_3900_1_45 (ec47247_3900_1_1123 P L) (ec47247_3900_1_1191 P L)

omit hL in
theorem ec47247_3900_1_1220 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3900_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_642) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_642 ec47247_3900_1_45 (ec47247_3900_1_1123 P L) (ec47247_3900_1_1191 P L)

omit hL in
theorem ec47247_3900_1_1221 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_642 (ec47247_3900_1_1123 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_642 ec47247_3900_1_45 (ec47247_3900_1_1123 P L) (ec47247_3900_1_1191 P L)

omit hL in
theorem ec47247_3900_1_1238 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) ec47247_3900_1_373 ec47247_3900_1_847 → @Eq.{1} Real ec47247_3900_1_373 ec47247_3900_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_858 ec47247_3900_1_847) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1138 P L ec47247_3900_1_45 ec47247_3900_1_373 ec47247_3900_1_858 ec47247_3900_1_847 (ec47247_3900_1_1220 P L)

omit hL in
theorem ec47247_3900_1_1240 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real ec47247_3900_1_39 ec47247_3900_1_77 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_876 ec47247_3900_1_866) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1171 P L (ec47247_3900_1_1164 P L)

omit hL in
theorem ec47247_3900_1_1241 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_876 ec47247_3900_1_866) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1240 P L ec47247_3900_1_128

omit hL in
theorem ec47247_3900_1_1249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_446 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_629) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_629 (ec47247_3900_1_446 P) (ec47247_3900_1_1122 P L) (ec47247_3900_1_1221 P L)

omit hL in
theorem ec47247_3900_1_1250 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_629 (ec47247_3900_1_1122 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_629 (ec47247_3900_1_446 P) (ec47247_3900_1_1122 P L) (ec47247_3900_1_1221 P L)

omit hL in
theorem ec47247_3900_1_1251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_446 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_629) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_629 (ec47247_3900_1_446 P) (ec47247_3900_1_1122 P L) (ec47247_3900_1_1221 P L)

omit hL in
theorem ec47247_3900_1_1264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 1562294349986201599)) ec47247_3900_1_997) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_997 Bool.false (nat_lit 1562294349986201599) (ec47247_3900_1_1241 P L)

omit hL in
theorem ec47247_3900_1_1265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_3900_1_446 P))) (Nat.mul (nat_lit 65536) ec47247_3900_1_849) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1142 P L (ec47247_3900_1_446 P) ec47247_3900_1_849 (nat_lit 65536) (ec47247_3900_1_1249 P L)

omit hL in
theorem ec47247_3900_1_1275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real ec47247_3900_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3900_1_40) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_870 ec47247_3900_1_859) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1170 P L (ec47247_3900_1_1192 P L)

omit hL in
theorem ec47247_3900_1_1276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_870 ec47247_3900_1_859) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1275 P L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 5))

omit hL in
theorem ec47247_3900_1_1281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_610 (ec47247_3900_1_1120 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_610 ec47247_3900_1_373 (ec47247_3900_1_1120 P L) (ec47247_3900_1_1250 P L)

omit hL in
theorem ec47247_3900_1_1282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) ec47247_3900_1_373 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_610) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_610 ec47247_3900_1_373 (ec47247_3900_1_1120 P L) (ec47247_3900_1_1250 P L)

omit hL in
theorem ec47247_3900_1_1283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3900_1_373) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_610) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_610 ec47247_3900_1_373 (ec47247_3900_1_1120 P L) (ec47247_3900_1_1250 P L)

omit hL in
theorem ec47247_3900_1_1290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_436 P) ec47247_3900_1_135) ec47247_3900_1_913 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_3900_1_446 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_436 P) ec47247_3900_1_135) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_853 ec47247_3900_1_913) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1141 P L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_3900_1_446 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_436 P) ec47247_3900_1_135) ec47247_3900_1_853 ec47247_3900_1_913 (ec47247_3900_1_1265 P L)

omit hL in
theorem ec47247_3900_1_1296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 5207647833292799)) ec47247_3900_1_994) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_994 Bool.false (nat_lit 5207647833292799) (ec47247_3900_1_1276 P L)

omit hL in
theorem ec47247_3900_1_1303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (ec47247_3900_1_96 P) ec47247_3900_1_836 → @LE.le.{0} Real Real.instLE ec47247_3900_1_373 (ec47247_3900_1_96 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_846 ec47247_3900_1_836) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1140 P L ec47247_3900_1_373 (ec47247_3900_1_96 P) ec47247_3900_1_846 ec47247_3900_1_836 (ec47247_3900_1_1283 P L)

omit hL in
theorem ec47247_3900_1_1309 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_584 (ec47247_3900_1_1118 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_584 ec47247_3900_1_49 (ec47247_3900_1_1118 P L) (ec47247_3900_1_1281 P L)

omit hL in
theorem ec47247_3900_1_1310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) ec47247_3900_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_584) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_584 ec47247_3900_1_49 (ec47247_3900_1_1118 P L) (ec47247_3900_1_1281 P L)

omit hL in
theorem ec47247_3900_1_1311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3900_1_49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_584) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_584 ec47247_3900_1_49 (ec47247_3900_1_1118 P L) (ec47247_3900_1_1281 P L)

omit hL in
theorem ec47247_3900_1_1315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_998 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_996 ec47247_3900_1_998) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_996 ec47247_3900_1_998 Bool.false Bool.false (ec47247_3900_1_1296 P L)

omit hL in
theorem ec47247_3900_1_1320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) ec47247_3900_1_87 ec47247_3900_1_829 → @Eq.{1} Real ec47247_3900_1_49 ec47247_3900_1_87 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_843 ec47247_3900_1_829) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1143 P L ec47247_3900_1_49 ec47247_3900_1_87 ec47247_3900_1_843 ec47247_3900_1_829 (ec47247_3900_1_1311 P L)

omit hL in
theorem ec47247_3900_1_1328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_96 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_567) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_567 (ec47247_3900_1_96 P) (ec47247_3900_1_1117 P L) (ec47247_3900_1_1309 P L)

omit hL in
theorem ec47247_3900_1_1329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_567 (ec47247_3900_1_1117 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_567 (ec47247_3900_1_96 P) (ec47247_3900_1_1117 P L) (ec47247_3900_1_1309 P L)

omit hL in
theorem ec47247_3900_1_1330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_96 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_567) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_567 (ec47247_3900_1_96 P) (ec47247_3900_1_1117 P L) (ec47247_3900_1_1309 P L)

omit hL in
theorem ec47247_3900_1_1335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (ec47247_3900_1_64 P) ec47247_3900_1_725 → @LE.le.{0} Real Real.instLE (ec47247_3900_1_96 P) (ec47247_3900_1_64 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_837 ec47247_3900_1_725) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1140 P L (ec47247_3900_1_96 P) (ec47247_3900_1_64 P) ec47247_3900_1_837 ec47247_3900_1_725 (ec47247_3900_1_1330 P L)

omit hL in
theorem ec47247_3900_1_1336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) ec47247_3900_1_49 ec47247_3900_1_842 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_96 P) ec47247_3900_1_49) (Nat.add ec47247_3900_1_836 ec47247_3900_1_842) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1136 P L (ec47247_3900_1_96 P) ec47247_3900_1_49 ec47247_3900_1_836 ec47247_3900_1_842 (ec47247_3900_1_1328 P L)

omit hL in
theorem ec47247_3900_1_1338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_416 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_556) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_556 (ec47247_3900_1_416 P) (ec47247_3900_1_1115 P L) (ec47247_3900_1_1329 P L)

omit hL in
theorem ec47247_3900_1_1339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_556 (ec47247_3900_1_1115 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_556 (ec47247_3900_1_416 P) (ec47247_3900_1_1115 P L) (ec47247_3900_1_1329 P L)

omit hL in
theorem ec47247_3900_1_1340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_416 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_556) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_556 (ec47247_3900_1_416 P) (ec47247_3900_1_1115 P L) (ec47247_3900_1_1329 P L)

omit hL in
theorem ec47247_3900_1_1341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_416 P))) ec47247_3900_1_832 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1144 P L (ec47247_3900_1_416 P) ec47247_3900_1_832 (ec47247_3900_1_1340 P L)

omit hL in
theorem ec47247_3900_1_1342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (ec47247_3900_1_237 P) ec47247_3900_1_977 → @Eq.{1} Real (ec47247_3900_1_416 P) (ec47247_3900_1_237 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_831 ec47247_3900_1_977) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1143 P L (ec47247_3900_1_416 P) (ec47247_3900_1_237 P) ec47247_3900_1_831 ec47247_3900_1_977 (ec47247_3900_1_1338 P L)

omit hL in
theorem ec47247_3900_1_1345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3900_1_44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_544) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_544 ec47247_3900_1_44 (ec47247_3900_1_1110 P L) (ec47247_3900_1_1339 P L)

omit hL in
theorem ec47247_3900_1_1346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) ec47247_3900_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_544) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_544 ec47247_3900_1_44 (ec47247_3900_1_1110 P L) (ec47247_3900_1_1339 P L)

omit hL in
theorem ec47247_3900_1_1347 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_544 (ec47247_3900_1_1110 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_544 ec47247_3900_1_44 (ec47247_3900_1_1110 P L) (ec47247_3900_1_1339 P L)

omit hL in
theorem ec47247_3900_1_1351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (ec47247_3900_1_444 P) ec47247_3900_1_821 → @Eq.{1} Real (ec47247_3900_1_444 P) (ec47247_3900_1_428 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_832 ec47247_3900_1_821) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1138 P L (ec47247_3900_1_428 P) (ec47247_3900_1_444 P) ec47247_3900_1_832 ec47247_3900_1_821 (ec47247_3900_1_1341 P L)

omit hL in
theorem ec47247_3900_1_1356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec47247_3900_1_44)) (Nat.mul (nat_lit 6) ec47247_3900_1_825) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1142 P L ec47247_3900_1_44 ec47247_3900_1_825 (nat_lit 6) (ec47247_3900_1_1345 P L)

omit hL in
theorem ec47247_3900_1_1357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec47247_3900_1_44) (Nat.mul (nat_lit 3) ec47247_3900_1_824) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1139 P L ec47247_3900_1_44 ec47247_3900_1_824 (nat_lit 3) (ec47247_3900_1_1346 P L)

omit hL in
theorem ec47247_3900_1_1362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_444 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_533) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_533 (ec47247_3900_1_444 P) (ec47247_3900_1_1107 P L) (ec47247_3900_1_1347 P L)

omit hL in
theorem ec47247_3900_1_1363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_533 (ec47247_3900_1_1107 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_533 (ec47247_3900_1_444 P) (ec47247_3900_1_1107 P L) (ec47247_3900_1_1347 P L)

omit hL in
theorem ec47247_3900_1_1364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_444 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_533) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_533 (ec47247_3900_1_444 P) (ec47247_3900_1_1107 P L) (ec47247_3900_1_1347 P L)

omit hL in
theorem ec47247_3900_1_1369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3900_1_39) ec47247_3900_1_864 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec47247_3900_1_91 ec47247_3900_1_39)) (Nat.add ec47247_3900_1_828 ec47247_3900_1_864) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1137 P L ec47247_3900_1_91 ec47247_3900_1_39 ec47247_3900_1_828 ec47247_3900_1_864 (ec47247_3900_1_1356 P L)

omit hL in
theorem ec47247_3900_1_1372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real ec47247_3900_1_373 ec47247_3900_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_858 ec47247_3900_1_847) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1238 P L (ec47247_3900_1_1282 P L)

omit hL in
theorem ec47247_3900_1_1373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_858 ec47247_3900_1_847) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1372 P L ec47247_3900_1_574

omit hL in
theorem ec47247_3900_1_1374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_517 (ec47247_3900_1_1104 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_517 (ec47247_3900_1_21 L) (ec47247_3900_1_1104 P L) (ec47247_3900_1_1363 P L)

omit hL in
theorem ec47247_3900_1_1375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_21 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_517) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_517 (ec47247_3900_1_21 L) (ec47247_3900_1_1104 P L) (ec47247_3900_1_1363 P L)

omit hL in
theorem ec47247_3900_1_1376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_21 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_517) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_517 (ec47247_3900_1_21 L) (ec47247_3900_1_1104 P L) (ec47247_3900_1_1363 P L)

omit hL in
theorem ec47247_3900_1_1377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 1562294349986201599)) ec47247_3900_1_986) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_986 Bool.false (nat_lit 1562294349986201599) (ec47247_3900_1_1373 P L)

omit hL in
theorem ec47247_3900_1_1378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_444 P)) ec47247_3900_1_820 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_21 L) (ec47247_3900_1_444 P))) (Nat.add ec47247_3900_1_817 ec47247_3900_1_820) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1137 P L (ec47247_3900_1_21 L) (ec47247_3900_1_444 P) ec47247_3900_1_817 ec47247_3900_1_820 (ec47247_3900_1_1376 P L)

omit hL in
theorem ec47247_3900_1_1381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_493 (ec47247_3900_1_1102 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_493 (ec47247_3900_1_46 P) (ec47247_3900_1_1102 P L) (ec47247_3900_1_1374 P L)

omit hL in
theorem ec47247_3900_1_1382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_46 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_493) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_493 (ec47247_3900_1_46 P) (ec47247_3900_1_1102 P L) (ec47247_3900_1_1374 P L)

omit hL in
theorem ec47247_3900_1_1383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_46 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_493) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_493 (ec47247_3900_1_46 P) (ec47247_3900_1_1102 P L) (ec47247_3900_1_1374 P L)

omit hL in
theorem ec47247_3900_1_1384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1033 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_988 ec47247_3900_1_1033) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_988 ec47247_3900_1_1033 Bool.false Bool.false (ec47247_3900_1_1377 P L)

omit hL in
theorem ec47247_3900_1_1385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (ec47247_3900_1_98 P) ec47247_3900_1_806 → @Eq.{1} Real (ec47247_3900_1_98 P) (ec47247_3900_1_46 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_810 ec47247_3900_1_806) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1138 P L (ec47247_3900_1_46 P) (ec47247_3900_1_98 P) ec47247_3900_1_810 ec47247_3900_1_806 (ec47247_3900_1_1382 P L)

omit hL in
theorem ec47247_3900_1_1388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_485 (ec47247_3900_1_1100 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_485 (ec47247_3900_1_98 P) (ec47247_3900_1_1100 P L) (ec47247_3900_1_1381 P L)

omit hL in
theorem ec47247_3900_1_1389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_98 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_485) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_485 (ec47247_3900_1_98 P) (ec47247_3900_1_1100 P L) (ec47247_3900_1_1381 P L)

omit hL in
theorem ec47247_3900_1_1390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_98 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_485) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_485 (ec47247_3900_1_98 P) (ec47247_3900_1_1100 P L) (ec47247_3900_1_1381 P L)

omit hL in
theorem ec47247_3900_1_1393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_996 ec47247_3900_1_998) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1315 P L (ec47247_3900_1_1264 P L)

omit hL in
theorem ec47247_3900_1_1397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec47247_3900_1_91 ec47247_3900_1_39)) (Nat.add ec47247_3900_1_828 ec47247_3900_1_864) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1369 P L (ec47247_3900_1_1166 P L)

omit hL in
theorem ec47247_3900_1_1400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3900_1_43) ec47247_3900_1_860 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_98 P) ec47247_3900_1_43)) (Nat.add ec47247_3900_1_805 ec47247_3900_1_860) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1137 P L (ec47247_3900_1_98 P) ec47247_3900_1_43 ec47247_3900_1_805 ec47247_3900_1_860 (ec47247_3900_1_1390 P L)

omit hL in
theorem ec47247_3900_1_1403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_470 (ec47247_3900_1_1098 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_470 (ec47247_3900_1_507 P L) (ec47247_3900_1_1098 P L) (ec47247_3900_1_1388 P L)

omit hL in
theorem ec47247_3900_1_1404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_507 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_470) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_470 (ec47247_3900_1_507 P L) (ec47247_3900_1_1098 P L) (ec47247_3900_1_1388 P L)

omit hL in
theorem ec47247_3900_1_1405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_507 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_470) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_470 (ec47247_3900_1_507 P L) (ec47247_3900_1_1098 P L) (ec47247_3900_1_1388 P L)

omit hL in
theorem ec47247_3900_1_1406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1062 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1050 ec47247_3900_1_1062) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_1050 ec47247_3900_1_1062 Bool.false Bool.false (ec47247_3900_1_1393 P L)

omit hL in
theorem ec47247_3900_1_1408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) ec47247_3900_1_45 ec47247_3900_1_854 → @Eq.{1} Real ec47247_3900_1_45 ec47247_3900_1_200 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_984 ec47247_3900_1_854) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1138 P L ec47247_3900_1_200 ec47247_3900_1_45 ec47247_3900_1_984 ec47247_3900_1_854 (ec47247_3900_1_1397 P L)

omit hL in
theorem ec47247_3900_1_1409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_3900_1_507 P L))) (Nat.mul (nat_lit 65536) ec47247_3900_1_800) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1142 P L (ec47247_3900_1_507 P L) ec47247_3900_1_800 (nat_lit 65536) (ec47247_3900_1_1405 P L)

omit hL in
theorem ec47247_3900_1_1410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_489 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_460) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_460 (ec47247_3900_1_489 P L) (ec47247_3900_1_1094 P L) (ec47247_3900_1_1403 P L)

omit hL in
theorem ec47247_3900_1_1411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_460 (ec47247_3900_1_1094 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_460 (ec47247_3900_1_489 P L) (ec47247_3900_1_1094 P L) (ec47247_3900_1_1403 P L)

omit hL in
theorem ec47247_3900_1_1412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_489 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_460) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_460 (ec47247_3900_1_489 P L) (ec47247_3900_1_1094 P L) (ec47247_3900_1_1403 P L)

omit hL in
theorem ec47247_3900_1_1413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE ec47247_3900_1_373 (ec47247_3900_1_96 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_846 ec47247_3900_1_836) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1303 P L (ec47247_3900_1_1328 P L)

omit hL in
theorem ec47247_3900_1_1414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_489 P L) ec47247_3900_1_135) ec47247_3900_1_924 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_3900_1_507 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_489 P L) ec47247_3900_1_135) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_804 ec47247_3900_1_924) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1141 P L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_3900_1_507 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_489 P L) ec47247_3900_1_135) ec47247_3900_1_804 ec47247_3900_1_924 (ec47247_3900_1_1409 P L)

omit hL in
theorem ec47247_3900_1_1415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) ec47247_3900_1_135 ec47247_3900_1_701 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_489 P L) ec47247_3900_1_135) (Nat.add ec47247_3900_1_796 ec47247_3900_1_701) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1136 P L (ec47247_3900_1_489 P L) ec47247_3900_1_135 ec47247_3900_1_796 ec47247_3900_1_701 (ec47247_3900_1_1412 P L)

omit hL in
theorem ec47247_3900_1_1416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec47247_3900_1_690 P L)) ec47247_3900_1_791 → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec47247_3900_1_690 P L)) (ec47247_3900_1_489 P L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_794 ec47247_3900_1_791) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1138 P L (ec47247_3900_1_489 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec47247_3900_1_690 P L)) ec47247_3900_1_794 ec47247_3900_1_791 (ec47247_3900_1_1410 P L)

omit hL in
theorem ec47247_3900_1_1418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_437 (ec47247_3900_1_1077 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_437 (ec47247_3900_1_63 P) (ec47247_3900_1_1077 P L) (ec47247_3900_1_1411 P L)

omit hL in
theorem ec47247_3900_1_1419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_63 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_437) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_437 (ec47247_3900_1_63 P) (ec47247_3900_1_1077 P L) (ec47247_3900_1_1411 P L)

omit hL in
theorem ec47247_3900_1_1420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_63 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_437) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_437 (ec47247_3900_1_63 P) (ec47247_3900_1_1077 P L) (ec47247_3900_1_1411 P L)

omit hL in
theorem ec47247_3900_1_1423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_96 P) ec47247_3900_1_49) (Nat.add ec47247_3900_1_836 ec47247_3900_1_842) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1336 P L (ec47247_3900_1_1310 P L)

omit hL in
theorem ec47247_3900_1_1425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (ec47247_3900_1_448 P) ec47247_3900_1_785 → @Eq.{1} Real (ec47247_3900_1_448 P) (ec47247_3900_1_63 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_790 ec47247_3900_1_785) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1138 P L (ec47247_3900_1_63 P) (ec47247_3900_1_448 P) ec47247_3900_1_790 ec47247_3900_1_785 (ec47247_3900_1_1419 P L)

omit hL in
theorem ec47247_3900_1_1426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_690 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_420) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_420 (ec47247_3900_1_690 P L) (ec47247_3900_1_1073 P L) (ec47247_3900_1_1418 P L)

omit hL in
theorem ec47247_3900_1_1427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_420 (ec47247_3900_1_1073 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_420 (ec47247_3900_1_690 P L) (ec47247_3900_1_1073 P L) (ec47247_3900_1_1418 P L)

omit hL in
theorem ec47247_3900_1_1428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_690 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_420) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_420 (ec47247_3900_1_690 P L) (ec47247_3900_1_1073 P L) (ec47247_3900_1_1418 P L)

omit hL in
theorem ec47247_3900_1_1430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec47247_3900_1_690 P L)) (Nat.mul (nat_lit 2) ec47247_3900_1_786) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1139 P L (ec47247_3900_1_690 P L) ec47247_3900_1_786 (nat_lit 2) (ec47247_3900_1_1426 P L)

omit hL in
theorem ec47247_3900_1_1431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_432 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_402) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_402 (ec47247_3900_1_432 P) (ec47247_3900_1_1067 P L) (ec47247_3900_1_1427 P L)

omit hL in
theorem ec47247_3900_1_1432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_402 (ec47247_3900_1_1067 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_402 (ec47247_3900_1_432 P) (ec47247_3900_1_1067 P L) (ec47247_3900_1_1427 P L)

omit hL in
theorem ec47247_3900_1_1433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_432 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_402) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_402 (ec47247_3900_1_432 P) (ec47247_3900_1_1067 P L) (ec47247_3900_1_1427 P L)

omit hL in
theorem ec47247_3900_1_1434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_98 P) ec47247_3900_1_43)) (Nat.add ec47247_3900_1_805 ec47247_3900_1_860) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1400 P L (ec47247_3900_1_1193 P L)

omit hL in
theorem ec47247_3900_1_1435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec47247_3900_1_432 P)) (Nat.mul (nat_lit 5) ec47247_3900_1_781) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1139 P L (ec47247_3900_1_432 P) ec47247_3900_1_781 (nat_lit 5) (ec47247_3900_1_1431 P L)

omit hL in
theorem ec47247_3900_1_1436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) ec47247_3900_1_135 ec47247_3900_1_701 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_436 P) ec47247_3900_1_135) (Nat.add ec47247_3900_1_782 ec47247_3900_1_701) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1136 P L (ec47247_3900_1_436 P) ec47247_3900_1_135 ec47247_3900_1_782 ec47247_3900_1_701 (ec47247_3900_1_1433 P L)

omit hL in
theorem ec47247_3900_1_1437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (ec47247_3900_1_450 P) ec47247_3900_1_753 → @Eq.{1} Real (ec47247_3900_1_450 P) (ec47247_3900_1_432 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_782 ec47247_3900_1_753) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1138 P L (ec47247_3900_1_432 P) (ec47247_3900_1_450 P) ec47247_3900_1_782 ec47247_3900_1_753 (ec47247_3900_1_1433 P L)

omit hL in
theorem ec47247_3900_1_1439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_388 (ec47247_3900_1_1066 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_388 (ec47247_3900_1_400 P) (ec47247_3900_1_1066 P L) (ec47247_3900_1_1432 P L)

omit hL in
theorem ec47247_3900_1_1440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_400 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_388) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_388 (ec47247_3900_1_400 P) (ec47247_3900_1_1066 P L) (ec47247_3900_1_1432 P L)

omit hL in
theorem ec47247_3900_1_1441 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_400 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_388) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_388 (ec47247_3900_1_400 P) (ec47247_3900_1_1066 P L) (ec47247_3900_1_1432 P L)

omit hL in
theorem ec47247_3900_1_1442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (ec47247_3900_1_446 P) ec47247_3900_1_851 → @Eq.{1} Real (ec47247_3900_1_446 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_98 P) ec47247_3900_1_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_975 ec47247_3900_1_851) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1138 P L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_98 P) ec47247_3900_1_43) (ec47247_3900_1_446 P) ec47247_3900_1_975 ec47247_3900_1_851 (ec47247_3900_1_1434 P L)

omit hL in
theorem ec47247_3900_1_1443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (ec47247_3900_1_429 P) ec47247_3900_1_741 → @Eq.{1} Real (ec47247_3900_1_429 P) (ec47247_3900_1_400 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_776 ec47247_3900_1_741) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1138 P L (ec47247_3900_1_400 P) (ec47247_3900_1_429 P) ec47247_3900_1_776 ec47247_3900_1_741 (ec47247_3900_1_1440 P L)

omit hL in
theorem ec47247_3900_1_1444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_376 (ec47247_3900_1_1051 P L) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_376 (ec47247_3900_1_698 P L) (ec47247_3900_1_1051 P L) (ec47247_3900_1_1439 P L)

omit hL in
theorem ec47247_3900_1_1445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_698 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_376) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_376 (ec47247_3900_1_698 P L) (ec47247_3900_1_1051 P L) (ec47247_3900_1_1439 P L)

omit hL in
theorem ec47247_3900_1_1446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_698 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_376) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_376 (ec47247_3900_1_698 P L) (ec47247_3900_1_1051 P L) (ec47247_3900_1_1439 P L)

omit hL in
theorem ec47247_3900_1_1448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real ec47247_3900_1_49 ec47247_3900_1_87 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_843 ec47247_3900_1_829) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1320 P L (ec47247_3900_1_1357 P L)

omit hL in
theorem ec47247_3900_1_1449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_843 ec47247_3900_1_829) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1448 P L ec47247_3900_1_124

omit hL in
theorem ec47247_3900_1_1452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real ec47247_3900_1_45 ec47247_3900_1_200 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_984 ec47247_3900_1_854) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1408 P L (ec47247_3900_1_1219 P L)

omit hL in
theorem ec47247_3900_1_1453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_984 ec47247_3900_1_854) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1452 P L ec47247_3900_1_232

omit hL in
theorem ec47247_3900_1_1455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_690 P L)) ec47247_3900_1_787 → @Eq.{1} Real (ec47247_3900_1_698 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_690 P L)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_771 ec47247_3900_1_787) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1143 P L (ec47247_3900_1_698 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_690 P L)) ec47247_3900_1_771 ec47247_3900_1_787 (ec47247_3900_1_1446 P L)

omit hL in
theorem ec47247_3900_1_1456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 1638399)) ec47247_3900_1_976) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_976 Bool.false (nat_lit 1638399) (ec47247_3900_1_1449 P L)

omit hL in
theorem ec47247_3900_1_1457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_716 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_360) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_360 (ec47247_3900_1_716 P L) (ec47247_3900_1_1044 P) (ec47247_3900_1_1444 P L)

omit hL in
theorem ec47247_3900_1_1458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_716 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_360) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_360 (ec47247_3900_1_716 P L) (ec47247_3900_1_1044 P) (ec47247_3900_1_1444 P L)

omit hL in
theorem ec47247_3900_1_1459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_360 (ec47247_3900_1_1044 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_360 (ec47247_3900_1_716 P L) (ec47247_3900_1_1044 P) (ec47247_3900_1_1444 P L)

omit hL in
theorem ec47247_3900_1_1460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 1562294349986201599)) ec47247_3900_1_1031) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_1031 Bool.false (nat_lit 1562294349986201599) (ec47247_3900_1_1453 P L)

omit hL in
theorem ec47247_3900_1_1461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (ec47247_3900_1_698 P L) ec47247_3900_1_772 → @Eq.{1} Real (ec47247_3900_1_716 P L) (ec47247_3900_1_698 P L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_767 ec47247_3900_1_772) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1143 P L (ec47247_3900_1_716 P L) (ec47247_3900_1_698 P L) ec47247_3900_1_767 ec47247_3900_1_772 (ec47247_3900_1_1457 P L)

omit hL in
theorem ec47247_3900_1_1462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_450 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_343) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_343 (ec47247_3900_1_450 P) (ec47247_3900_1_1034 P) (ec47247_3900_1_1459 P L)

omit hL in
theorem ec47247_3900_1_1463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_343 (ec47247_3900_1_1034 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_343 (ec47247_3900_1_450 P) (ec47247_3900_1_1034 P) (ec47247_3900_1_1459 P L)

omit hL in
theorem ec47247_3900_1_1464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_450 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_343) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_343 (ec47247_3900_1_450 P) (ec47247_3900_1_1034 P) (ec47247_3900_1_1459 P L)

omit hL in
theorem ec47247_3900_1_1465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_3900_1_450 P))) (Nat.mul (nat_lit 4) ec47247_3900_1_752) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1142 P L (ec47247_3900_1_450 P) ec47247_3900_1_752 (nat_lit 4) (ec47247_3900_1_1462 P L)

omit hL in
theorem ec47247_3900_1_1466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_332 (ec47247_3900_1_1014 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_332 (ec47247_3900_1_572 P) (ec47247_3900_1_1014 P) (ec47247_3900_1_1463 P L)

omit hL in
theorem ec47247_3900_1_1467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_572 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_332) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_332 (ec47247_3900_1_572 P) (ec47247_3900_1_1014 P) (ec47247_3900_1_1463 P L)

omit hL in
theorem ec47247_3900_1_1468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_572 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_332) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_332 (ec47247_3900_1_572 P) (ec47247_3900_1_1014 P) (ec47247_3900_1_1463 P L)

omit hL in
theorem ec47247_3900_1_1471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (ec47247_3900_1_572 P) ec47247_3900_1_748 → @Eq.{1} Real (ec47247_3900_1_572 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_3900_1_450 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_768 ec47247_3900_1_748) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1138 P L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_3900_1_450 P)) (ec47247_3900_1_572 P) ec47247_3900_1_768 ec47247_3900_1_748 (ec47247_3900_1_1465 P L)

omit hL in
theorem ec47247_3900_1_1472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (ec47247_3900_1_716 P L) ec47247_3900_1_760 → @LT.lt.{0} Real Real.instLT (ec47247_3900_1_572 P) (ec47247_3900_1_716 P L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_749 ec47247_3900_1_760) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1141 P L (ec47247_3900_1_572 P) (ec47247_3900_1_716 P L) ec47247_3900_1_749 ec47247_3900_1_760 (ec47247_3900_1_1467 P L)

omit hL in
theorem ec47247_3900_1_1473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_316 (ec47247_3900_1_1004 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_316 (ec47247_3900_1_48 P) (ec47247_3900_1_1004 P) (ec47247_3900_1_1466 P L)

omit hL in
theorem ec47247_3900_1_1474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_48 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_316) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_316 (ec47247_3900_1_48 P) (ec47247_3900_1_1004 P) (ec47247_3900_1_1466 P L)

omit hL in
theorem ec47247_3900_1_1475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_48 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_316) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_316 (ec47247_3900_1_48 P) (ec47247_3900_1_1004 P) (ec47247_3900_1_1466 P L)

omit hL in
theorem ec47247_3900_1_1478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_444 P) (ec47247_3900_1_428 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_832 ec47247_3900_1_821) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1351 P L (ec47247_3900_1_1364 P L)

omit hL in
theorem ec47247_3900_1_1481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_429 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_298) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_298 (ec47247_3900_1_429 P) (ec47247_3900_1_972 P) (ec47247_3900_1_1473 P L)

omit hL in
theorem ec47247_3900_1_1482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_429 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_298) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_298 (ec47247_3900_1_429 P) (ec47247_3900_1_972 P) (ec47247_3900_1_1473 P L)

omit hL in
theorem ec47247_3900_1_1483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_298 (ec47247_3900_1_972 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_298 (ec47247_3900_1_429 P) (ec47247_3900_1_972 P) (ec47247_3900_1_1473 P L)

omit hL in
theorem ec47247_3900_1_1486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_48 P)) ec47247_3900_1_745 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_429 P) (ec47247_3900_1_48 P))) (Nat.add ec47247_3900_1_740 ec47247_3900_1_745) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1137 P L (ec47247_3900_1_429 P) (ec47247_3900_1_48 P) ec47247_3900_1_740 ec47247_3900_1_745 (ec47247_3900_1_1481 P L)

omit hL in
theorem ec47247_3900_1_1487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_284 (ec47247_3900_1_922 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_284 (ec47247_3900_1_495 P) (ec47247_3900_1_922 P) (ec47247_3900_1_1483 P L)

omit hL in
theorem ec47247_3900_1_1488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_495 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_284) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_284 (ec47247_3900_1_495 P) (ec47247_3900_1_922 P) (ec47247_3900_1_1483 P L)

omit hL in
theorem ec47247_3900_1_1489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_495 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_284) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_284 (ec47247_3900_1_495 P) (ec47247_3900_1_922 P) (ec47247_3900_1_1483 P L)

omit hL in
theorem ec47247_3900_1_1490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_381 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_243) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_243 (ec47247_3900_1_381 P) (ec47247_3900_1_868 P) (ec47247_3900_1_1487 P L)

omit hL in
theorem ec47247_3900_1_1491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_243 (ec47247_3900_1_868 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_243 (ec47247_3900_1_381 P) (ec47247_3900_1_868 P) (ec47247_3900_1_1487 P L)

omit hL in
theorem ec47247_3900_1_1492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_381 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_243) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_243 (ec47247_3900_1_381 P) (ec47247_3900_1_868 P) (ec47247_3900_1_1487 P L)

omit hL in
theorem ec47247_3900_1_1493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (ec47247_3900_1_21 L) ec47247_3900_1_818 → @LE.le.{0} Real Real.instLE (ec47247_3900_1_495 P) (ec47247_3900_1_21 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_738 ec47247_3900_1_818) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1140 P L (ec47247_3900_1_495 P) (ec47247_3900_1_21 L) ec47247_3900_1_738 ec47247_3900_1_818 (ec47247_3900_1_1488 P L)

omit hL in
theorem ec47247_3900_1_1495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_21 L) (ec47247_3900_1_444 P))) (Nat.add ec47247_3900_1_817 ec47247_3900_1_820) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1378 P L (ec47247_3900_1_1362 P L)

omit hL in
theorem ec47247_3900_1_1496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_226 (ec47247_3900_1_751 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_226 (ec47247_3900_1_401 P) (ec47247_3900_1_751 P) (ec47247_3900_1_1491 P L)

omit hL in
theorem ec47247_3900_1_1497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_401 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_226) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_226 (ec47247_3900_1_401 P) (ec47247_3900_1_751 P) (ec47247_3900_1_1491 P L)

omit hL in
theorem ec47247_3900_1_1498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_401 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_226) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_226 (ec47247_3900_1_401 P) (ec47247_3900_1_751 P) (ec47247_3900_1_1491 P L)

omit hL in
theorem ec47247_3900_1_1499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (ec47247_3900_1_401 P) ec47247_3900_1_730 → @Eq.{1} Real (ec47247_3900_1_401 P) (ec47247_3900_1_381 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_736 ec47247_3900_1_730) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1138 P L (ec47247_3900_1_381 P) (ec47247_3900_1_401 P) ec47247_3900_1_736 ec47247_3900_1_730 (ec47247_3900_1_1492 P L)

omit hL in
theorem ec47247_3900_1_1500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_446 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_98 P) ec47247_3900_1_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_975 ec47247_3900_1_851) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1442 P L (ec47247_3900_1_1251 P L)

omit hL in
theorem ec47247_3900_1_1501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (ec47247_3900_1_507 P L) ec47247_3900_1_801 → @Eq.{1} Real (ec47247_3900_1_507 P L) (ec47247_3900_1_477 P L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_966 ec47247_3900_1_801) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1138 P L (ec47247_3900_1_477 P L) (ec47247_3900_1_507 P L) ec47247_3900_1_966 ec47247_3900_1_801 (ec47247_3900_1_1495 P L)

omit hL in
theorem ec47247_3900_1_1502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_64 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_181) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_181 (ec47247_3900_1_64 P) (ec47247_3900_1_724 P) (ec47247_3900_1_1496 P L)

omit hL in
theorem ec47247_3900_1_1503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_64 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_181) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_181 (ec47247_3900_1_64 P) (ec47247_3900_1_724 P) (ec47247_3900_1_1496 P L)

omit hL in
theorem ec47247_3900_1_1504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_181 (ec47247_3900_1_724 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_181 (ec47247_3900_1_64 P) (ec47247_3900_1_724 P) (ec47247_3900_1_1496 P L)

omit hL in
theorem ec47247_3900_1_1505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (ec47247_3900_1_48 P) ec47247_3900_1_744 → @LE.le.{0} Real Real.instLE (ec47247_3900_1_401 P) (ec47247_3900_1_48 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_729 ec47247_3900_1_744) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1140 P L (ec47247_3900_1_401 P) (ec47247_3900_1_48 P) ec47247_3900_1_729 ec47247_3900_1_744 (ec47247_3900_1_1497 P L)

omit hL in
theorem ec47247_3900_1_1507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_114 (ec47247_3900_1_530 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_114 (ec47247_3900_1_333 P) (ec47247_3900_1_530 P) (ec47247_3900_1_1504 P L)

omit hL in
theorem ec47247_3900_1_1508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (ec47247_3900_1_333 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_114 (ec47247_3900_1_333 P) (ec47247_3900_1_530 P) (ec47247_3900_1_1504 P L)

omit hL in
theorem ec47247_3900_1_1509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_333 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_114 (ec47247_3900_1_333 P) (ec47247_3900_1_530 P) (ec47247_3900_1_1504 P L)

omit hL in
theorem ec47247_3900_1_1510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec47247_3900_1_64 P))) (Nat.mul (nat_lit 300) ec47247_3900_1_727) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1142 P L (ec47247_3900_1_64 P) ec47247_3900_1_727 (nat_lit 300) (ec47247_3900_1_1503 P L)

omit hL in
theorem ec47247_3900_1_1512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_69 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_3900_1_458 (ec47247_3900_1_1507 P L)

omit hL in
theorem ec47247_3900_1_1513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_69 ec47247_3900_1_458 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_69 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_3900_1_458 (ec47247_3900_1_1507 P L)

omit hL in
theorem ec47247_3900_1_1514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_69 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_3900_1_458 (ec47247_3900_1_1507 P L)

omit hL in
theorem ec47247_3900_1_1515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (ec47247_3900_1_333 P) ec47247_3900_1_719 → @Eq.{1} Real (ec47247_3900_1_333 P) (ec47247_3900_1_103 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_733 ec47247_3900_1_719) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1138 P L (ec47247_3900_1_103 P) (ec47247_3900_1_333 P) ec47247_3900_1_733 ec47247_3900_1_719 (ec47247_3900_1_1510 P L)

omit hL in
theorem ec47247_3900_1_1516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (ec47247_3900_1_46 P) ec47247_3900_1_813 → @LE.le.{0} Real Real.instLE (ec47247_3900_1_333 P) (ec47247_3900_1_46 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_722 ec47247_3900_1_813) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1140 P L (ec47247_3900_1_333 P) (ec47247_3900_1_46 P) ec47247_3900_1_722 ec47247_3900_1_813 (ec47247_3900_1_1509 P L)

omit hL in
theorem ec47247_3900_1_1517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) ec47247_3900_1_329 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 ec47247_3900_1_0) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L ec47247_3900_1_0 ec47247_3900_1_329 ec47247_3900_1_211 (ec47247_3900_1_1513 P L)

omit hL in
theorem ec47247_3900_1_1518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3900_1_329) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 ec47247_3900_1_0) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L ec47247_3900_1_0 ec47247_3900_1_329 ec47247_3900_1_211 (ec47247_3900_1_1513 P L)

omit hL in
theorem ec47247_3900_1_1519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L) ec47247_3900_1_0 ec47247_3900_1_211 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1131 P L ec47247_3900_1_0 ec47247_3900_1_329 ec47247_3900_1_211 (ec47247_3900_1_1513 P L)

omit hL in
theorem ec47247_3900_1_1520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec47247_3900_1_712 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1144 P L (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_3900_1_712 (ec47247_3900_1_1512 P L)

omit hL in
theorem ec47247_3900_1_1521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 10000) ec47247_3900_1_711) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1142 P L (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_3900_1_711 (nat_lit 10000) (ec47247_3900_1_1514 P L)

omit hL in
theorem ec47247_3900_1_1522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 300) ec47247_3900_1_712) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1139 P L (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_3900_1_712 (nat_lit 300) (ec47247_3900_1_1512 P L)

omit hL in
theorem ec47247_3900_1_1523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_416 P) (ec47247_3900_1_237 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_831 ec47247_3900_1_977) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1342 P L (ec47247_3900_1_1423 P L)

omit hL in
theorem ec47247_3900_1_1524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) ec47247_3900_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_3900_1_687 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1129 P L (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316655595033627904676)) (ec47247_3900_1_1519 P L)

omit hL in
theorem ec47247_3900_1_1525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316655595033627904676) ec47247_3900_1_687 (ec47247_3900_1_1128 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_3900_1_83) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_3900_1_687 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1132 P L (nat_lit 1) ec47247_3900_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316655595033627904676)) (ec47247_3900_1_1519 P L)

omit hL in
theorem ec47247_3900_1_1526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_3900_1_329) (Nat.mul (nat_lit 100) ec47247_3900_1_703) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1139 P L ec47247_3900_1_329 ec47247_3900_1_703 (nat_lit 100) (ec47247_3900_1_1517 P L)

omit hL in
theorem ec47247_3900_1_1527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec47247_3900_1_329)) (Nat.mul (nat_lit 594) ec47247_3900_1_706) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1142 P L ec47247_3900_1_329 ec47247_3900_1_706 (nat_lit 594) (ec47247_3900_1_1518 P L)

omit hL in
theorem ec47247_3900_1_1528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_41 P))) ec47247_3900_1_721 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1144 P L (ec47247_3900_1_41 P) ec47247_3900_1_721 (ec47247_3900_1_1522 P L)

omit hL in
theorem ec47247_3900_1_1529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) ec47247_3900_1_44 ec47247_3900_1_824 → @Eq.{1} Real ec47247_3900_1_44 ec47247_3900_1_329 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_706 ec47247_3900_1_824) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1138 P L ec47247_3900_1_329 ec47247_3900_1_44 ec47247_3900_1_706 ec47247_3900_1_824 (ec47247_3900_1_1518 P L)

omit hL in
theorem ec47247_3900_1_1530 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (ec47247_3900_1_63 P) ec47247_3900_1_792 → @Eq.{1} Real (ec47247_3900_1_63 P) (ec47247_3900_1_18 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_712 ec47247_3900_1_792) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1138 P L (ec47247_3900_1_18 P) (ec47247_3900_1_63 P) ec47247_3900_1_712 ec47247_3900_1_792 (ec47247_3900_1_1520 P L)

omit hL in
theorem ec47247_3900_1_1531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (ec47247_3900_1_381 P) ec47247_3900_1_734 → @Eq.{1} Real (ec47247_3900_1_381 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_723 ec47247_3900_1_734) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1138 P L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec47247_3900_1_381 P) ec47247_3900_1_723 ec47247_3900_1_734 (ec47247_3900_1_1521 P L)

omit hL in
theorem ec47247_3900_1_1533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_98 P) (ec47247_3900_1_46 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_810 ec47247_3900_1_806) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1385 P L (ec47247_3900_1_1389 P L)

omit hL in
theorem ec47247_3900_1_1534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_810 ec47247_3900_1_806) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1533 P L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))

omit hL in
theorem ec47247_3900_1_1535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec47247_3900_1_83) (Nat.mul (nat_lit 1048576) ec47247_3900_1_693) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1139 P L ec47247_3900_1_83 ec47247_3900_1_693 (nat_lit 1048576) (ec47247_3900_1_1524 P L)

omit hL in
theorem ec47247_3900_1_1536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec47247_3900_1_83)) (Nat.mul (nat_lit 69) ec47247_3900_1_696) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1142 P L ec47247_3900_1_83 ec47247_3900_1_696 (nat_lit 69) (ec47247_3900_1_1525 P L)

omit hL in
theorem ec47247_3900_1_1537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (ec47247_3900_1_400 P) ec47247_3900_1_774 → @Eq.{1} Real (ec47247_3900_1_400 P) (ec47247_3900_1_75 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_721 ec47247_3900_1_774) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1138 P L (ec47247_3900_1_75 P) (ec47247_3900_1_400 P) ec47247_3900_1_721 ec47247_3900_1_774 (ec47247_3900_1_1528 P L)

omit hL in
theorem ec47247_3900_1_1538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) ec47247_3900_1_95 ec47247_3900_1_873 → @LE.le.{0} Real Real.instLE ec47247_3900_1_348 ec47247_3900_1_95 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_715 ec47247_3900_1_873) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1140 P L ec47247_3900_1_348 ec47247_3900_1_95 ec47247_3900_1_715 ec47247_3900_1_873 (ec47247_3900_1_1527 P L)

omit hL in
theorem ec47247_3900_1_1541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 5207647833292799)) ec47247_3900_1_962) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_962 Bool.false (nat_lit 5207647833292799) (ec47247_3900_1_1534 P L)

omit hL in
theorem ec47247_3900_1_1543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3900_1_83 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add (nat_lit 0) ec47247_3900_1_693) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1141 P L OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_3900_1_83 (nat_lit 0) ec47247_3900_1_693 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_3900_1_1133 P L)) (ec47247_3900_1_1524 P L)

omit hL in
theorem ec47247_3900_1_1544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add (nat_lit 0) ec47247_3900_1_693) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1543 P L OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hL in
theorem ec47247_3900_1_1545 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) ec47247_3900_1_347 ec47247_3900_1_708 → @LT.lt.{0} Real Real.instLT ec47247_3900_1_127 ec47247_3900_1_347 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_705 ec47247_3900_1_708) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1141 P L ec47247_3900_1_127 ec47247_3900_1_347 ec47247_3900_1_705 ec47247_3900_1_708 (ec47247_3900_1_1536 P L)

omit hL in
theorem ec47247_3900_1_1546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 21383784709092748543)) ec47247_3900_1_700) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_700 Bool.true (nat_lit 21383784709092748543) (ec47247_3900_1_1544 P L)

omit hL in
theorem ec47247_3900_1_1547 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_973 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_964 ec47247_3900_1_973) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_964 ec47247_3900_1_973 Bool.false Bool.false (ec47247_3900_1_1541 P L)

omit hL in
theorem ec47247_3900_1_1548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE ec47247_3900_1_348 ec47247_3900_1_95 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_715 ec47247_3900_1_873) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1538 P L (ec47247_3900_1_1139 P L ec47247_3900_1_40 ec47247_3900_1_870 (nat_lit 256) (ec47247_3900_1_1154 P L))

omit hL in
theorem ec47247_3900_1_1549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_715 ec47247_3900_1_873) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1548 P L ec47247_3900_1_240

omit hL in
theorem ec47247_3900_1_1550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 36595931453452799)) ec47247_3900_1_956) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_956 Bool.false (nat_lit 36595931453452799) (ec47247_3900_1_1549 P L)

omit hL in
theorem ec47247_3900_1_1551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1038 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_959 ec47247_3900_1_1038) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_959 ec47247_3900_1_1038 Bool.false Bool.false (ec47247_3900_1_1550 P L)

omit hL in
theorem ec47247_3900_1_1554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_988 ec47247_3900_1_1033) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1384 P L (ec47247_3900_1_1460 P L)

omit hL in
theorem ec47247_3900_1_1555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec47247_3900_1_690 P L)) (ec47247_3900_1_489 P L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_794 ec47247_3900_1_791) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1416 P L (ec47247_3900_1_1430 P L)

omit hL in
theorem ec47247_3900_1_1556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_794 ec47247_3900_1_791) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1555 P L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec47247_3900_1_690 P L) (ec47247_3900_1_480 P L) Bool.false (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec47247_3900_1_480 P L) ec47247_3900_1_335 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec47247_3900_1_305 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))

omit hL in
theorem ec47247_3900_1_1557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (ec47247_3900_1_96 P) (ec47247_3900_1_64 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_837 ec47247_3900_1_725) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1335 P L (ec47247_3900_1_1502 P L)

omit hL in
theorem ec47247_3900_1_1559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 24)) ec47247_3900_1_955) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_955 Bool.false (nat_lit 24) (ec47247_3900_1_1556 P L)

omit hL in
theorem ec47247_3900_1_1561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_448 P) (ec47247_3900_1_63 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_790 ec47247_3900_1_785) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1425 P L (ec47247_3900_1_1435 P L)

omit hL in
theorem ec47247_3900_1_1562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_790 ec47247_3900_1_785) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1561 P L (ec47247_3900_1_775 P)

omit hL in
theorem ec47247_3900_1_1564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (ec47247_3900_1_495 P) (ec47247_3900_1_21 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_738 ec47247_3900_1_818) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1493 P L (ec47247_3900_1_1375 P L)

omit hL in
theorem ec47247_3900_1_1565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 15892479999)) ec47247_3900_1_952) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_952 Bool.false (nat_lit 15892479999) (ec47247_3900_1_1562 P L)

omit hL in
theorem ec47247_3900_1_1568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_957 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_954 ec47247_3900_1_957) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_954 ec47247_3900_1_957 Bool.false Bool.false (ec47247_3900_1_1565 P L)

omit hL in
theorem ec47247_3900_1_1569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_698 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_3900_1_690 P L)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_771 ec47247_3900_1_787) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1455 P L (ec47247_3900_1_1428 P L)

omit hL in
theorem ec47247_3900_1_1570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_771 ec47247_3900_1_787) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1569 P L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec47247_3900_1_685 P L))

omit hL in
theorem ec47247_3900_1_1571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real ec47247_3900_1_44 ec47247_3900_1_329 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_706 ec47247_3900_1_824) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1529 P L (ec47247_3900_1_1346 P L)

omit hL in
theorem ec47247_3900_1_1572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_706 ec47247_3900_1_824) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1571 P L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit hL in
theorem ec47247_3900_1_1573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 49)) ec47247_3900_1_947) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_947 Bool.false (nat_lit 49) (ec47247_3900_1_1570 P L)

omit hL in
theorem ec47247_3900_1_1574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 9373766099912294399)) ec47247_3900_1_937) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_937 Bool.false (nat_lit 9373766099912294399) (ec47247_3900_1_1572 P L)

omit hL in
theorem ec47247_3900_1_1575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_919 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_950 ec47247_3900_1_919) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_950 ec47247_3900_1_919 Bool.false Bool.false (ec47247_3900_1_1573 P L)

omit hL in
theorem ec47247_3900_1_1576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_978 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_943 ec47247_3900_1_978) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_943 ec47247_3900_1_978 Bool.false Bool.false (ec47247_3900_1_1574 P L)

omit hL in
theorem ec47247_3900_1_1577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_450 P) (ec47247_3900_1_432 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_782 ec47247_3900_1_753) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1437 P L (ec47247_3900_1_1464 P L)

omit hL in
theorem ec47247_3900_1_1578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_782 ec47247_3900_1_753) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1577 P L (ec47247_3900_1_427 P).2

omit hL in
theorem ec47247_3900_1_1579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (ec47247_3900_1_333 P) (ec47247_3900_1_46 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_722 ec47247_3900_1_813) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1516 P L (ec47247_3900_1_1383 P L)

omit hL in
theorem ec47247_3900_1_1581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_507 P L) (ec47247_3900_1_477 P L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_966 ec47247_3900_1_801) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1501 P L (ec47247_3900_1_1404 P L)

omit hL in
theorem ec47247_3900_1_1582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 199)) ec47247_3900_1_941) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_941 Bool.false (nat_lit 199) (ec47247_3900_1_1578 P L)

omit hL in
theorem ec47247_3900_1_1583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_716 P L) (ec47247_3900_1_698 P L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_767 ec47247_3900_1_772) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1461 P L (ec47247_3900_1_1445 P L)

omit hL in
theorem ec47247_3900_1_1584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_767 ec47247_3900_1_772) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1583 P L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_3900_1_698 P L)).2

omit hL in
theorem ec47247_3900_1_1587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 49)) ec47247_3900_1_938) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_938 Bool.false (nat_lit 49) (ec47247_3900_1_1584 P L)

omit hL in
theorem ec47247_3900_1_1590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_902 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_942 ec47247_3900_1_902) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_942 ec47247_3900_1_902 Bool.false Bool.false (ec47247_3900_1_1587 P L)

omit hL in
theorem ec47247_3900_1_1592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_429 P) (ec47247_3900_1_400 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_776 ec47247_3900_1_741) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1443 P L (ec47247_3900_1_1482 P L)

omit hL in
theorem ec47247_3900_1_1594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LT.lt.{0} Real Real.instLT (ec47247_3900_1_572 P) (ec47247_3900_1_716 P L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_749 ec47247_3900_1_760) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1472 P L (ec47247_3900_1_1458 P L)

omit hL in
theorem ec47247_3900_1_1597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_572 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_3900_1_450 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_768 ec47247_3900_1_748) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1471 P L (ec47247_3900_1_1468 P L)

omit hL in
theorem ec47247_3900_1_1598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_768 ec47247_3900_1_748) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1597 P L (ec47247_3900_1_513 P).2.1

omit hL in
theorem ec47247_3900_1_1599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_63 P) (ec47247_3900_1_18 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_712 ec47247_3900_1_792) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1530 P L (ec47247_3900_1_1420 P L)

omit hL in
theorem ec47247_3900_1_1600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_712 ec47247_3900_1_792) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1599 P L (ec47247_3900_1_8 P)

omit hL in
theorem ec47247_3900_1_1601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 49)) ec47247_3900_1_929) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_929 Bool.false (nat_lit 49) (ec47247_3900_1_1598 P L)

omit hL in
theorem ec47247_3900_1_1602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_489 P L) ec47247_3900_1_135) (Nat.add ec47247_3900_1_796 ec47247_3900_1_701) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1415 P L (ec47247_3900_1_1535 P L)

omit hL in
theorem ec47247_3900_1_1603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 15892479999)) ec47247_3900_1_923) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_923 Bool.false (nat_lit 15892479999) (ec47247_3900_1_1600 P L)

omit hL in
theorem ec47247_3900_1_1604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1047 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_926 ec47247_3900_1_1047) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_926 ec47247_3900_1_1047 Bool.false Bool.false (ec47247_3900_1_1603 P L)

omit hL in
theorem ec47247_3900_1_1606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_429 P) (ec47247_3900_1_48 P))) (Nat.add ec47247_3900_1_740 ec47247_3900_1_745) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1486 P L (ec47247_3900_1_1475 P L)

omit hL in
theorem ec47247_3900_1_1608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (ec47247_3900_1_495 P) ec47247_3900_1_737 → @Eq.{1} Real (ec47247_3900_1_495 P) (ec47247_3900_1_467 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_916 ec47247_3900_1_737) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1138 P L (ec47247_3900_1_467 P) (ec47247_3900_1_495 P) ec47247_3900_1_916 ec47247_3900_1_737 (ec47247_3900_1_1606 P L)

omit hL in
theorem ec47247_3900_1_1609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_3900_1_1133 P L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_436 P) ec47247_3900_1_135) (Nat.add ec47247_3900_1_782 ec47247_3900_1_701) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1436 P L (ec47247_3900_1_1535 P L)

omit hL in
theorem ec47247_3900_1_1610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_400 P) (ec47247_3900_1_75 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_721 ec47247_3900_1_774) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1537 P L (ec47247_3900_1_1441 P L)

omit hL in
theorem ec47247_3900_1_1613 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LE.le.{0} Real Real.instLE (ec47247_3900_1_401 P) (ec47247_3900_1_48 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_729 ec47247_3900_1_744) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1505 P L (ec47247_3900_1_1474 P L)

omit hL in
theorem ec47247_3900_1_1617 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_401 P) (ec47247_3900_1_381 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_736 ec47247_3900_1_730) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1499 P L (ec47247_3900_1_1498 P L)

omit hL in
theorem ec47247_3900_1_1621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_381 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_723 ec47247_3900_1_734) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1531 P L (ec47247_3900_1_1490 P L)

omit hL in
theorem ec47247_3900_1_1622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_723 ec47247_3900_1_734) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1621 P L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec47247_3900_1_381 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec47247_3900_1_310 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000))))

omit hL in
theorem ec47247_3900_1_1623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_333 P) (ec47247_3900_1_103 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_733 ec47247_3900_1_719) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1515 P L (ec47247_3900_1_1508 P L)

omit hL in
theorem ec47247_3900_1_1625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 1638399)) ec47247_3900_1_900) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_900 Bool.false (nat_lit 1638399) (ec47247_3900_1_1622 P L)

omit hL in
theorem ec47247_3900_1_1628 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_3900_1_446 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_436 P) ec47247_3900_1_135) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_853 ec47247_3900_1_913) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1290 P L (ec47247_3900_1_1609 P L)

omit hL in
theorem ec47247_3900_1_1632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LT.lt.{0} Real Real.instLT ec47247_3900_1_127 ec47247_3900_1_347 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_705 ec47247_3900_1_708) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1545 P L (ec47247_3900_1_1526 P L)

omit hL in
theorem ec47247_3900_1_1633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_705 ec47247_3900_1_708) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1632 P L OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit hL in
theorem ec47247_3900_1_1634 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.mul (Nat.succ (nat_lit 311117493832632575)) ec47247_3900_1_887) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1135 P L ec47247_3900_1_887 Bool.true (nat_lit 311117493832632575) (ec47247_3900_1_1633 P L)

omit hL in
theorem ec47247_3900_1_1635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_901 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_890 ec47247_3900_1_901) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_890 ec47247_3900_1_901 Bool.true Bool.false (ec47247_3900_1_1634 P L)

omit hL in
theorem ec47247_3900_1_1636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_943 ec47247_3900_1_978) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1576 P L (ec47247_3900_1_1456 P L)

omit hL in
theorem ec47247_3900_1_1637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1064 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1041 ec47247_3900_1_1064) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_1041 ec47247_3900_1_1064 Bool.false Bool.false (ec47247_3900_1_1636 P L)

omit hL in
theorem ec47247_3900_1_1638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_3900_1_507 P L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_3900_1_489 P L) ec47247_3900_1_135) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_804 ec47247_3900_1_924) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1414 P L (ec47247_3900_1_1602 P L)

omit hL in
theorem ec47247_3900_1_1646 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), @Eq.{1} Real (ec47247_3900_1_495 P) (ec47247_3900_1_467 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_916 ec47247_3900_1_737) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1608 P L (ec47247_3900_1_1489 P L)

omit hL in
theorem ec47247_3900_1_1650 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_954 ec47247_3900_1_957) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1568 P L (ec47247_3900_1_1559 P L)

omit hL in
theorem ec47247_3900_1_1651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1065 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1039 ec47247_3900_1_1065) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_1039 ec47247_3900_1_1065 Bool.false Bool.false (ec47247_3900_1_1650 P L)

omit hL in
theorem ec47247_3900_1_1657 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_942 ec47247_3900_1_902) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1590 P L (ec47247_3900_1_1625 P L)

omit hL in
theorem ec47247_3900_1_1659 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1041 ec47247_3900_1_1064) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1637 P L (ec47247_3900_1_1554 P L)

omit hL in
theorem ec47247_3900_1_1662 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) ec47247_3900_1_1105 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add ec47247_3900_1_1101 ec47247_3900_1_1105) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L ec47247_3900_1_1101 ec47247_3900_1_1105 Bool.false Bool.false (ec47247_3900_1_1659 P L)

omit hL in
theorem ec47247_3900_1_1802 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_3900_1_1133 P L) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (L : Real) ↦ ec47247_3900_1_1134 P L

omit hL in
theorem ec47247_4868_1_13 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

omit hL in
theorem ec47247_4868_1_17 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_4868_1_13 P).2

omit hL in
theorem ec47247_4868_1_94 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec47247_4868_1_86) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec47247_4868_1_86 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

omit hL in
theorem ec47247_4868_1_97 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_4868_1_96 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_4868_1_96 P))) (ec47247_4868_1_96 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_4868_1_96 P)

omit hL in
theorem ec47247_4868_1_101 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_4868_1_96 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_4868_1_97 P).1

omit hL in
theorem ec47247_4868_1_107 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_4868_1_106 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_4868_1_106 P))) (ec47247_4868_1_106 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_4868_1_106 P)

omit hL in
theorem ec47247_4868_1_114 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_4868_1_108 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4868_1_108 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_4868_1_108 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4868_1_108 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec47247_4868_1_108 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4868_1_108 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec47247_4868_1_108 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4868_1_108 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_4868_1_108 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4868_1_108 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_4868_1_108 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4868_1_108 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_4868_1_108 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4868_1_108 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_4868_1_108 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4868_1_108 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_4868_1_108 P) → @LE.le.{0} Real Real.instLE (ec47247_4868_1_108 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4868_1_108 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4868_1_108 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4868_1_108 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4868_1_108 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_4868_1_108 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4868_1_108 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4868_1_108 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_4868_1_108 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec47247_4868_1_108 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hL in
theorem ec47247_4868_1_127 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_4868_1_125 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_4868_1_125 P))) (ec47247_4868_1_125 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_4868_1_125 P)

omit hL in
theorem ec47247_4868_1_128 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_4868_1_125 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_4868_1_127 P).1

omit hL in
theorem ec47247_4868_1_148 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_4868_1_81 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @LT.lt.le.{0} Real Real.instPreorder (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_4868_1_81 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span_pos P ec47247_4868_1_75)

omit hL in
theorem ec47247_4868_1_234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_4868_1_108 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_4868_1_114 P).1 (ec47247_4868_1_107 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_4868_1_98 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec47247_4868_1_101 P) (ec47247_4868_1_17 P))

omit hL in
theorem ec47247_4868_1_271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) {y : Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing}, (∀ (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.ABC.Transport.Match (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec47247_4868_1_23 P L) (fun (i : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) ↦ ec47247_4868_1_214 P C L A (@Prod.mk.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) i j)) (fun (i : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) ↦ y (@Prod.mk.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) i j)) (ec47247_4868_1_153 P)) → @OAI.NumberTheory.ABC.Transport.Match (Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instFintypeProd.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (ec47247_4868_1_23 P L) (ec47247_4868_1_118 P C A)) (ec47247_4868_1_214 P C L A) y (ec47247_4868_1_153 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.match_batch (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (ec47247_4868_1_23 P L) (ec47247_4868_1_118 P C A) (ec47247_4868_1_153 P) (ec47247_4868_1_214 P C L A)

omit hL in
theorem ec47247_4868_1_318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) {y : Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) → @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing}, (∀ (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A), @OAI.NumberTheory.ABC.Transport.Match (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (ec47247_4868_1_23 P L) (fun (i : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) ↦ ec47247_4868_1_214 P C L A (@Prod.mk.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) i j)) (fun (i : OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) ↦ y (@Prod.mk.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) i j)) (ec47247_4868_1_153 P)) → @OAI.NumberTheory.ABC.Transport.Match (Prod.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A)) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@instFintypeProd.{0, 0} (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) L) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C (ec47247_4868_1_111 P) A) (ec47247_4868_1_23 P L) (ec47247_4868_1_118 P C A)) (ec47247_4868_1_214 P C L A) y (ec47247_4868_1_153 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (L : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) ↦ @ec47247_4868_1_271 P C L A

end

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

theorem ec82752_1634_1_580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec82752_1634_1_547 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec82752_1634_1_570 P).1

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportSchedule
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

@[reducible] noncomputable def ec91734_2311_1_470 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2311_1_468

@[reducible] noncomputable def ec91734_2311_1_471 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2311_1_468

@[reducible] noncomputable def ec91734_2311_1_647 :
    Nat :=
  ec91734_2311_1_471 ec91734_2311_1_372

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


