-- Prove2me | Definitions.hex_00.hex_2d.Def_OAIQ844VE509
-- name    : OAIQ844VE509
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T04:13:10.293762+00:00
-- url     : https://prove2.me/theorems/002d616b-e536-5b85-b64e-fbb969a1f00d
-- title:
--   Definitions bundle OAIQ844VE509 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 182 declarations of OpenAI's Lean: 178 definitions and 4 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1706`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1708`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1725`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1728`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1736`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1746`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1749`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1763`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1766`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1786`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1789`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1791`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1796`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1800`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1803`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1812`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1816`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1820`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1822`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1825`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1827`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1828`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1836`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1841`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1846`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1848`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1851`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1856`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1857`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1860`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1867`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1869`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1870`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1871`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1876`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1877`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1879`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1880`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1884`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1885` and 138 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE502`, `OAIQ844VE504` and `OAIQ844VE508` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE517`, `OAIQ844VE518` and `OAIQ844VE519`.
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
import Definitions.hex_19.hex_fd.Def_OAIQ844VE502
import Definitions.hex_46.hex_78.Def_OAIQ844VE504
import Definitions.hex_e1.hex_c3.Def_OAIQ844VE508

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
@[reducible] noncomputable def ec85815_5526_1_329 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_238

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_329

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_443 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_392

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_458 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_386

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_462 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_443

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_468 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_432

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_469 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_458

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_483 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_474

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_497 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_466

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_498 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_477

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_500 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_468

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_502 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_462

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_503 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_469

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_518 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_483

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_520 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_497

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_521 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_498

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_523 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_503

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_524 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_502

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_525 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_500

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_541 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_521

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_547 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_523

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_548 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_520

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_549 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_525

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_552 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_524

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_553 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_518

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_564 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_549

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_567 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_553

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_569 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_541

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_571 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_548

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_575 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_547

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_583 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_552

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_587 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_567

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_589 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_564

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_591 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_569

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_596 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_575

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_597 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_571

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_598 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_583

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_613 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_597

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_614 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_596

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_616 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_587

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_619 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_589

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_622 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_591

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_626 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_598

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_639 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_616

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_642 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_619

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_643 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_614

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_646 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_626

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_649 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_613

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_651 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_622

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_672 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_649

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_673 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_642

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_674 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_651

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_675 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_646

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_676 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_639

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_680 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_643

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_696 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_672

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_698 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_675

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_699 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_674

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_702 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_673

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_703 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_676

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_704 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_680

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_718 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_696

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_719 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_703

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_723 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_698

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_724 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_702

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_726 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_699

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_732 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_719

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_734 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_726

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_735 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_724

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_740 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_718

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_744 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_723

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_762 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_734

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_763 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_732

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_764 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_744

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_768 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_735

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_772 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_740

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_789 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_764

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_790 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_763

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_793 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_768

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_823 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_790

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_824 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_793

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_826 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_789

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_836 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_826

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_837 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_824

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_838 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_823

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_860 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_836

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_864 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_837

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_867 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_838

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_890 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_860

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_891 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_864

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_905 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_891

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1706 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_443) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_443 (ec85815_5526_1_683 P) (ec85815_5526_1_1608 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1708 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233322683185623430736093904924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_329) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233322683185623430736093904924) ec85815_5526_1_329 (ec85815_5526_1_108 P) (ec85815_5526_1_1684 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1725 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233322683185623430736093904924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_386) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233322683185623430736093904924) ec85815_5526_1_386 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5526_1_1708 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1728 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_483) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_483 (ec85815_5526_1_684 P) (ec85815_5526_1_1641 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1736 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_462) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_462 (ec85815_5526_1_189 P C) (ec85815_5526_1_1706 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1746 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_498) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) ec85815_5526_1_498 (ec85815_5526_1_529 P) (ec85815_5526_1_1696 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1749 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_468) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_468 (ec85815_5526_1_635 P) (ec85815_5526_1_1691 P C m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1763 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_521) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) ec85815_5526_1_521 (ec85815_5526_1_103 P) (ec85815_5526_1_1746 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1766 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_497) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) ec85815_5526_1_497 (ec85815_5526_1_783 P) (ec85815_5526_1_1703 P C f i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1786 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_500) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_500 (ec85815_5526_1_606 P) (ec85815_5526_1_1749 P C m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1789 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_502) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_502 (ec85815_5526_1_781 P) (ec85815_5526_1_1736 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1791 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233322683185623430736093904924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_458) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233322683185623430736093904924) ec85815_5526_1_458 (ec85815_5526_1_937 P C) (ec85815_5526_1_1725 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1796 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_518) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_518 (ec85815_5526_1_937 P C) (ec85815_5526_1_1728 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1800 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_520) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) ec85815_5526_1_520 (ec85815_5526_1_638 P) (ec85815_5526_1_1766 P C f i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1803 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_541) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) ec85815_5526_1_541 (ec85815_5526_1_635 P) (ec85815_5526_1_1763 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1812 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_524) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_524 (ec85815_5526_1_686 P) (ec85815_5526_1_1789 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1816 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233322683185623430736093904924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_469) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233322683185623430736093904924) ec85815_5526_1_469 (ec85815_5526_1_783 P) (ec85815_5526_1_1791 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1820 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_525) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_525 (ec85815_5526_1_937 P C) (ec85815_5526_1_1786 P C m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1822 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_553) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_553 (ec85815_5526_1_783 P) (ec85815_5526_1_1796 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1825 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_569) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) ec85815_5526_1_569 (ec85815_5526_1_606 P) (ec85815_5526_1_1803 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1827 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_548) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) ec85815_5526_1_548 (ec85815_5526_1_691 P) (ec85815_5526_1_1800 P C f i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1828 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_552) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_552 (ec85815_5526_1_78 P) (ec85815_5526_1_1812 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1836 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_567) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_567 (ec85815_5526_1_189 P C) (ec85815_5526_1_1822 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1841 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233322683185623430736093904924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_503) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233322683185623430736093904924) ec85815_5526_1_503 (ec85815_5526_1_691 P) (ec85815_5526_1_1816 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1846 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_571) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) ec85815_5526_1_571 (ec85815_5526_1_633 P) (ec85815_5526_1_1827 P C f i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1848 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_549) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_549 (ec85815_5526_1_783 P) (ec85815_5526_1_1820 P C m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1851 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_591) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) ec85815_5526_1_591 (ec85815_5526_1_797 P) (ec85815_5526_1_1825 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1856 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_583) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_583 (ec85815_5526_1_937 P C) (ec85815_5526_1_1828 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1857 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233322683185623430736093904924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_523) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233322683185623430736093904924) ec85815_5526_1_523 (ec85815_5526_1_633 P) (ec85815_5526_1_1841 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1860 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_564) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_564 (ec85815_5526_1_189 P C) (ec85815_5526_1_1848 P C m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1867 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_589) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_589 (ec85815_5526_1_129 m) (ec85815_5526_1_1860 P C m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1869 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_622) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) ec85815_5526_1_622 (ec85815_5526_1_685 P) (ec85815_5526_1_1851 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1870 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233322683185623430736093904924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_547) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233322683185623430736093904924) ec85815_5526_1_547 (ec85815_5526_1_611 P C f i) (ec85815_5526_1_1857 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1871 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_597) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) ec85815_5526_1_597 (ec85815_5526_1_935 P C) (ec85815_5526_1_1846 P C f i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1876 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_598) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_598 (ec85815_5526_1_783 P) (ec85815_5526_1_1856 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1877 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_587) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_587 (ec85815_5526_1_1372 P C f) (ec85815_5526_1_1836 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1879 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_619) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_619 (ec85815_5526_1_133 ν) (ec85815_5526_1_1867 P C m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1880 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_651) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) ec85815_5526_1_651 (ec85815_5526_1_78 P) (ec85815_5526_1_1869 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1884 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_626) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_626 (ec85815_5526_1_557 P C i) (ec85815_5526_1_1876 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1885 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_613) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) ec85815_5526_1_613 (ec85815_5526_1_788 P) (ec85815_5526_1_1871 P C f i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1886 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_642) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_642 (ec85815_5526_1_472 m ν) (ec85815_5526_1_1879 P C m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1892 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_674) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) ec85815_5526_1_674 (ec85815_5526_1_647 P) (ec85815_5526_1_1880 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1894 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_646) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_646 (ec85815_5526_1_290 P C) (ec85815_5526_1_1884 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1895 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_616) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_616 (ec85815_5526_1_1045 P C f) (ec85815_5526_1_1877 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1896 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_649) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) ec85815_5526_1_649 (ec85815_5526_1_189 P C) (ec85815_5526_1_1885 P C f i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1898 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_673) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_673 (ec85815_5526_1_576 P C) (ec85815_5526_1_1886 P C m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1903 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_675) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_675 (ec85815_5526_1_291 P i) (ec85815_5526_1_1894 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1905 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_699) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) ec85815_5526_1_699 ec85815_5526_1_594 (ec85815_5526_1_1892 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1908 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_672) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) ec85815_5526_1_672 (ec85815_5526_1_705 P) (ec85815_5526_1_1896 P C f i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1909 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_639) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_639 (ec85815_5526_1_797 P) (ec85815_5526_1_1895 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1911 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233322683185623430736093904924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_575) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233322683185623430736093904924) ec85815_5526_1_575 (ec85815_5526_1_1583 P C) (ec85815_5526_1_1870 P C f i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1912 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_702) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_702 (ec85815_5526_1_691 P) (ec85815_5526_1_1898 P C m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1913 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_726) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) ec85815_5526_1_726 (ec85815_5526_1_152 P) (ec85815_5526_1_1905 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1914 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_698) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_698 (ec85815_5526_1_644 P) (ec85815_5526_1_1903 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1916 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_676) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_676 (ec85815_5526_1_108 P) (ec85815_5526_1_1909 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1918 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_724) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_724 (ec85815_5526_1_78 P) (ec85815_5526_1_1912 P C m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1919 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) ec85815_5526_1_734) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) ec85815_5526_1_734 ec85815_5526_1_65 (ec85815_5526_1_1913 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1920 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_696) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) ec85815_5526_1_696 (ec85815_5526_1_684 P) (ec85815_5526_1_1908 P C f i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1922 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233322683185623430736093904924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_596) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233322683185623430736093904924) ec85815_5526_1_596 (ec85815_5526_1_635 P) (ec85815_5526_1_1911 P C f i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1928 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1934 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_723) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_723 (ec85815_5526_1_650 P) (ec85815_5526_1_1914 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1939 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_703) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_703 (ec85815_5526_1_691 P) (ec85815_5526_1_1916 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1941 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_735) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_735 (ec85815_5526_1_633 P) (ec85815_5526_1_1918 P C m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1942 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233322683185623430736093904924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_614) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233322683185623430736093904924) ec85815_5526_1_614 (ec85815_5526_1_606 P) (ec85815_5526_1_1922 P C f i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1943 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_718) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) ec85815_5526_1_718 (ec85815_5526_1_636 P C f i) (ec85815_5526_1_1920 P C f i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1945 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_719) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_719 (ec85815_5526_1_78 P) (ec85815_5526_1_1939 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1947 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233322683185623430736093904924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_643) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233322683185623430736093904924) ec85815_5526_1_643 (ec85815_5526_1_189 P C) (ec85815_5526_1_1942 P C f i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1948 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_744) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_744 (ec85815_5526_1_691 P) (ec85815_5526_1_1934 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1952 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2383319334323274069017800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2383319334323274069017800) ec85815_5526_1_740) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2383319334323274069017800) ec85815_5526_1_740 (ec85815_5526_1_515 f) (ec85815_5526_1_1943 P C f i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1954 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_768) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_768 ec85815_5526_1_594 (ec85815_5526_1_1941 P C m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1958 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2383319334323274069017800) ec85815_5526_1_772 (ec85815_5526_1_1952 P C f i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1959 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233322683185623430736093904924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233322683185623430736093904924) ec85815_5526_1_680) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233322683185623430736093904924) ec85815_5526_1_680 (ec85815_5526_1_684 P) (ec85815_5526_1_1947 P C f i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1975 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_732) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_732 (ec85815_5526_1_861 f) (ec85815_5526_1_1945 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1976 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_793) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_793 (ec85815_5526_1_152 P) (ec85815_5526_1_1954 P C m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1977 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_764) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_764 (ec85815_5526_1_633 P) (ec85815_5526_1_1948 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1980 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233322683185623430736093904924) ec85815_5526_1_704 (ec85815_5526_1_1959 P C f i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1995 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_824) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_824 (ec85815_5526_1_430 m ν) (ec85815_5526_1_1976 P C m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1996 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_763) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_763 (ec85815_5526_1_685 P) (ec85815_5526_1_1975 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1997 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_789) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_789 ec85815_5526_1_594 (ec85815_5526_1_1977 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2001 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_790) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_790 (ec85815_5526_1_167 P) (ec85815_5526_1_1996 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2002 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_826) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_826 (ec85815_5526_1_152 P) (ec85815_5526_1_1997 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2003 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_837) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_837 (ec85815_5526_1_565 P C) (ec85815_5526_1_1995 P C m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2007 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_823) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_823 (ec85815_5526_1_72 P) (ec85815_5526_1_2001 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2008 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_836) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_836 ec85815_5526_1_65 (ec85815_5526_1_2002 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2009 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_864) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_864 ec85815_5526_1_65 (ec85815_5526_1_2003 P C m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2011 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_860) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_860 ec85815_5526_1_71 (ec85815_5526_1_2008 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2012 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_891) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_891 ec85815_5526_1_71 (ec85815_5526_1_2009 P C m ν)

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
theorem ec27420_3653_1_289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27420_3653_1_9 P))) ec27420_3653_1_136 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec27420_3653_1_230 P) (ec27420_3653_1_9 P) ec27420_3653_1_136 (ec27420_3653_1_282 P)

omit hy in
theorem ec27420_3653_1_295 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) (ec27420_3653_1_77 P) ec27420_3653_1_155 → @Eq.{1} Real (ec27420_3653_1_77 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27420_3653_1_9 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_136 ec27420_3653_1_155) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_244 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27420_3653_1_9 P)) (ec27420_3653_1_77 P) ec27420_3653_1_136 ec27420_3653_1_155 (ec27420_3653_1_289 P)

omit hy in
theorem ec27420_3653_1_337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec27420_3653_1_77 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27420_3653_1_9 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_136 ec27420_3653_1_155) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_295 P (ec27420_3653_1_231 P ec27420_3653_1_76 (ec27420_3653_1_77 P) (ec27420_3653_1_222 P) (ec27420_3653_1_250 P))

omit hy in
theorem ec27420_3653_1_348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) ec27420_3653_1_111 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_204 ec27420_3653_1_111) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_238 P ec27420_3653_1_204 ec27420_3653_1_111 Bool.false Bool.true (ec27420_3653_1_345 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


