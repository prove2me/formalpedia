-- Prove2me | Definitions.hex_6b.hex_d2.Def_OAIQ844VE517
-- name    : OAIQ844VE517
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T04:38:53.458051+00:00
-- url     : https://prove2.me/theorems/6bd256b9-18a5-5bd2-8d95-7b065171028c
-- title:
--   Definitions bundle OAIQ844VE517 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 231 declarations of OpenAI's Lean: 224 definitions and 7 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1022`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1043`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1068`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1092`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_2013`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_2014`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_2016`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_2017`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_2019`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_2023`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_2026`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_2030`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_2047`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_2063`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_2067`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_2068`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_2071`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_2073`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_2074`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_2076`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_2077`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_2078`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_2082`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_3457`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_3460`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_3461`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_3462`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_3464`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_3479`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_3482`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_887`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_899`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_901`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_920`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_923`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_927`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_954` and 184 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE509`, `OAIQ844VE510` and `OAIQ844VE511` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE520`, `OAIQ844VE521`, `OAIQ844VE522`, `OAIQ844VE523`, `OAIQ844VE524`, `OAIQ844VE525`, `OAIQ844VE526` and `OAIQ844VE527`.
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
import Definitions.hex_00.hex_2d.Def_OAIQ844VE509
import Definitions.hex_2f.hex_4d.Def_OAIQ844VE510
import Definitions.hex_98.hex_9b.Def_OAIQ844VE511

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec85815_5526_1_887 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_867

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_899 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_890

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_901 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_887

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_920 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_905

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_923 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_899

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_927 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_901

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_954 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_920

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_977 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_927

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1022 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_977

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1043 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_1022

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1068 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_1043

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1092 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_1068

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_1092

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_1111

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_1122

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2013 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_838) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_838 (ec85815_5526_1_633 P) (ec85815_5526_1_2007 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2014 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_890) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_890 ec85815_5526_1_70 (ec85815_5526_1_2011 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2016 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_905) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_905 ec85815_5526_1_70 (ec85815_5526_1_2012 P C m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2017 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_867) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_867 (ec85815_5526_1_550 f) (ec85815_5526_1_2013 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2019 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) ec85815_5526_1_899) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) ec85815_5526_1_899 ec85815_5526_1_66 (ec85815_5526_1_2014 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2023 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2520173762854780928) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2520173762854780928) ec85815_5526_1_920) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2520173762854780928) ec85815_5526_1_920 ec85815_5526_1_66 (ec85815_5526_1_2016 P C m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2026 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_887) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_887 ec85815_5526_1_69 (ec85815_5526_1_2017 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2030 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2047 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2063 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_901) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_901 (ec85815_5526_1_647 P) (ec85815_5526_1_2026 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2067 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_927) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_927 (ec85815_5526_1_509 f) (ec85815_5526_1_2063 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2068 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_977) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_977 ec85815_5526_1_71 (ec85815_5526_1_2067 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2071 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_1022) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_1022 ec85815_5526_1_76 (ec85815_5526_1_2068 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2073 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_1043) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_1043 (ec85815_5526_1_50 f) (ec85815_5526_1_2071 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2074 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_1068) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_1068 ec85815_5526_1_66 (ec85815_5526_1_2073 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2076 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_1092) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_1092 ec85815_5526_1_594 (ec85815_5526_1_2074 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2077 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_1111) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_1111 (ec85815_5526_1_152 P) (ec85815_5526_1_2076 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2078 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 459069005434532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 459069005434532) ec85815_5526_1_1122) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 459069005434532) ec85815_5526_1_1122 (ec85815_5526_1_708 P) (ec85815_5526_1_2077 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2082 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_3457 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_611 P C f i

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_3460 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_221 P i

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_3461 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_169 P i

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_3462 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_5526_1_192 P C

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_3464 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_528 P C i

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_3479 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_1019 P C f

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_3482 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_1342 P C f

def ratio (P : ProbeParameters) := (8 * (P.s : ℝ)^2 / P.σ.a)^(P.s^3 : ℕ)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_1 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_5 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_9 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_11 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_14 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_16 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.leak P f

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_25 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_47 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ratio P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_48 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_28

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_52 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_18 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec85815_6426_1_12

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_55 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_24 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_56 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec85815_6426_1_17 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec85815_6426_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec85815_6426_1_17

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec85815_6426_1_15

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec85815_6426_1_17

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_33

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec85815_6426_1_0

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_67 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_6426_1_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec85815_6426_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec85815_6426_1_15

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_68 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_14 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_73 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_11 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec85815_6426_1_13

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec85815_6426_1_6

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_93 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_6426_1_24 (ec85815_6426_1_1 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_108 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_52 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_50

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_116 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_119 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_6426_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_6426_1_57

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_121 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_55 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec85815_6426_1_75

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_61

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_127 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec85815_6426_1_60 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec85815_6426_1_60

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_130 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_6426_1_68 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_131 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_93 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_133 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_6426_1_24 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prec P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.T P C))

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec85815_6426_1_123

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_113

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_124

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_157 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) (ec85815_6426_1_52 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_160 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec85815_6426_1_73 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_161 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_133 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_162 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec85815_6426_1_94 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_153

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_164 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6176709667332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6176709667332) (nat_lit 1) ec85815_6426_1_94 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6176709667332))

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_156

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_173 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25267124785108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25267124785108) (nat_lit 1) ec85815_6426_1_94 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25267124785108))

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_163

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_167

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_183

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_193 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_184

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_195 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_179 (ec85815_6426_1_14 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_192

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_199 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec85815_6426_1_12) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec85815_6426_1_12 (ec85815_6426_1_52 P) (ec85815_6426_1_116 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_193

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_203 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_6426_1_100 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ratio P) (ec85815_6426_1_133 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_204 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_179 (ec85815_6426_1_55 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_210 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_180 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) ec85815_6426_1_71

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_212 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_203 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_198

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_201

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_220 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_195 P ec85815_6426_1_65

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_221 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6176709667332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6176709667332) ec85815_6426_1_33 ec85815_6426_1_42 ec85815_6426_1_164

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_222 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_195 P ec85815_6426_1_69

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_225 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_217

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_219

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_228 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_24 (ec85815_6426_1_210 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_229 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_220 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_231 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_204 P ec85815_6426_1_58

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_232 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_204 P ec85815_6426_1_71

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_235 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_222 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_239 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_225

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_240 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_23 (ec85815_6426_1_220 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_241 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (f : Real) ↦ ec85815_6426_1_25 (ec85815_6426_1_207 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_226

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_245 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_228 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_246 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_232 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_248 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_231 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_249 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec85815_6426_1_53 (ec85815_6426_1_199 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_252 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec85815_6426_1_231 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_254 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_240 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_257 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_239

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_259 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_243

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_262 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_257

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_259

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_267 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_264

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_272 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (ν : Nat) ↦ ec85815_6426_1_155 (ec85815_6426_1_203 P C) (ec85815_6426_1_46 ν)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_273 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_6426_1_100 (ec85815_6426_1_206 f) (ec85815_6426_1_93 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_274 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (ν : Nat) ↦ ec85815_6426_1_100 (ec85815_6426_1_203 P C) (ec85815_6426_1_98 ν)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_276 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_100 ec85815_6426_1_230 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_278 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_6426_1_276 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_281 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_155 (ec85815_6426_1_52 P) ec85815_6426_1_208

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_282 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_274 P C ν)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_283 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_273 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_285 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_6426_1_281 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_286 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_100 (ec85815_6426_1_52 P) ec85815_6426_1_236

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_288 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_278 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_292 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_155 ec85815_6426_1_94 (ec85815_6426_1_220 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_293 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_6426_1_286 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_294 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_285 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_295 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_286 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_296 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_6426_1_286 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_297 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_100 ec85815_6426_1_94 (ec85815_6426_1_240 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_298 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_6426_1_25 (ec85815_6426_1_273 P C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_302 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_23 (ec85815_6426_1_292 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_303 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_297 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_309 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_302 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_311 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (ec85815_6426_1_297 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_314 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec85815_6426_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec85815_6426_1_6 ec85815_6426_1_255 ec85815_6426_1_162

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_317 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_100 (ec85815_6426_1_302 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_319 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_6426_1_100 (ec85815_6426_1_278 P) (ec85815_6426_1_93 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_322 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec85815_6426_1_31 (ec85815_6426_1_311 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_327 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_319 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_329 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_100 ec85815_6426_1_209 (ec85815_6426_1_231 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_330 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_6426_1_77 ec85815_6426_1_314

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_332 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6176709667332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_61) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6176709667332) ec85815_6426_1_61 ec85815_6426_1_227 ec85815_6426_1_221

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_338 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec85815_6426_1_0) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec85815_6426_1_0 (ec85815_6426_1_286 P) (ec85815_6426_1_157 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_343 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_329 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_348 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_317 P ec85815_6426_1_94

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_352 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_5 (ec85815_6426_1_329 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_357 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25267124785108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_28) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25267124785108) ec85815_6426_1_28 (ec85815_6426_1_303 P) ec85815_6426_1_173

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_362 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_100 (ec85815_6426_1_329 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_365 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec85815_6426_1_62 (ec85815_6426_1_338 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_377 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_6426_1_100 (ec85815_6426_1_273 P C f) ec85815_6426_1_233

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_378 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_362 P ec85815_6426_1_94

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_381 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6176709667332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_124) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6176709667332) ec85815_6426_1_124 ec85815_6426_1_39 ec85815_6426_1_332

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_384 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_377 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_396 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_317 P (ec85815_6426_1_231 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_405 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec85815_6426_1_396 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_418 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec85815_6426_1_15) :=
  fun (f : Real) ↦ ec85815_6426_1_67 (ec85815_6426_1_326 f) (ec85815_6426_1_241 f)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_423 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6176709667332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_156) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6176709667332) ec85815_6426_1_156 ec85815_6426_1_37 ec85815_6426_1_381

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_436 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec85815_6426_1_17) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_56 (ec85815_6426_1_231 P) (ec85815_6426_1_352 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_445 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (f : Real) ↦ ec85815_6426_1_119 (ec85815_6426_1_418 f)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_459 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25267124785108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_50) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25267124785108) ec85815_6426_1_50 (ec85815_6426_1_248 P) (ec85815_6426_1_357 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_463 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_127 (ec85815_6426_1_436 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_483 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_155 (ec85815_6426_1_329 P) (ec85815_6426_1_292 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_484 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6176709667332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_167) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6176709667332) ec85815_6426_1_167 ec85815_6426_1_43 ec85815_6426_1_423

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_489 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_362 P (ec85815_6426_1_302 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_491 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_483 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_495 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_489 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_499 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_495 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_500 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_5 (ec85815_6426_1_489 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_502 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25267124785108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_113) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25267124785108) ec85815_6426_1_113 ec85815_6426_1_49 (ec85815_6426_1_459 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_507 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec85815_6426_1_15) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_6426_1_67 (ec85815_6426_1_377 P C f) (ec85815_6426_1_298 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_514 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_362 P (ec85815_6426_1_348 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_518 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_6426_1_119 (ec85815_6426_1_507 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_524 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6176709667332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_184) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6176709667332) ec85815_6426_1_184 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_6426_1_484

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_554 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_100 (ec85815_6426_1_228 P) (ec85815_6426_1_491 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_555 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_179 (ec85815_6426_1_483 P) (ec85815_6426_1_210 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_559 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_555 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_560 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_554 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_568 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25267124785108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_153) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25267124785108) ec85815_6426_1_153 ec85815_6426_1_227 (ec85815_6426_1_502 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_589 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec85815_6426_1_13) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec85815_6426_1_13 (ec85815_6426_1_559 P) (ec85815_6426_1_160 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_607 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6176709667332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_193) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6176709667332) ec85815_6426_1_193 (ec85815_6426_1_235 P) (ec85815_6426_1_524 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_624 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25267124785108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_163) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25267124785108) ec85815_6426_1_163 (ec85815_6426_1_246 P) (ec85815_6426_1_568 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_628 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec85815_6426_1_17) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_56 (ec85815_6426_1_396 P) (ec85815_6426_1_500 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_631 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6176709667332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_201) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6176709667332) ec85815_6426_1_201 (ec85815_6426_1_68 P) (ec85815_6426_1_607 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_636 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_6426_1_127 (ec85815_6426_1_628 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_644 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25267124785108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_183) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25267124785108) ec85815_6426_1_183 (ec85815_6426_1_121 P) (ec85815_6426_1_624 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_650 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6176709667332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_219) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6176709667332) ec85815_6426_1_219 (ec85815_6426_1_73 P) (ec85815_6426_1_631 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_678 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25267124785108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_192) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25267124785108) ec85815_6426_1_192 (ec85815_6426_1_254 P) (ec85815_6426_1_644 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_694 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25267124785108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_198) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25267124785108) ec85815_6426_1_198 ec85815_6426_1_39 (ec85815_6426_1_678 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_696 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6176709667332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_226) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6176709667332) ec85815_6426_1_226 (ec85815_6426_1_294 P) (ec85815_6426_1_650 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_706 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec85815_6426_1_75) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec85815_6426_1_75 (ec85815_6426_1_554 P) (ec85815_6426_1_589 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_712 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec85815_6426_1_123) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec85815_6426_1_123 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_6426_1_706 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_717 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec85815_6426_1_145 (ec85815_6426_1_712 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_720 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25267124785108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_217) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25267124785108) ec85815_6426_1_217 (ec85815_6426_1_229 P) (ec85815_6426_1_694 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_728 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6176709667332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_243) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6176709667332) ec85815_6426_1_243 (ec85815_6426_1_286 P) (ec85815_6426_1_696 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_737 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25267124785108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_225) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25267124785108) ec85815_6426_1_225 (ec85815_6426_1_235 P) (ec85815_6426_1_720 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_745 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25267124785108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_239) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25267124785108) ec85815_6426_1_239 (ec85815_6426_1_68 P) (ec85815_6426_1_737 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_749 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6176709667332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_259) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6176709667332) ec85815_6426_1_259 (ec85815_6426_1_327 P C) (ec85815_6426_1_728 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_756 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25267124785108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_257) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25267124785108) ec85815_6426_1_257 ec85815_6426_1_261 (ec85815_6426_1_745 P)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_763 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6176709667332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6176709667332) ec85815_6426_1_264) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6176709667332) ec85815_6426_1_264 (ec85815_6426_1_288 P) (ec85815_6426_1_749 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_6426_1_764 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25267124785108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25267124785108) ec85815_6426_1_262) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25267124785108) ec85815_6426_1_262 (ec85815_6426_1_48 P) (ec85815_6426_1_756 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec27420_3653_1_343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) ec27420_3653_1_196 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_181 ec27420_3653_1_196) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_238 P ec27420_3653_1_181 ec27420_3653_1_196 Bool.false Bool.false (ec27420_3653_1_342 P)

omit hy in
theorem ec27420_3653_1_367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27420_3653_1_56 P) ec27420_3653_1_32) (Nat.add ec27420_3653_1_124 ec27420_3653_1_101) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_300 P (ec27420_3653_1_327 P)

omit hy in
theorem ec27420_3653_1_379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27420_3653_1_60 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27420_3653_1_56 P) ec27420_3653_1_32) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_137 ec27420_3653_1_168) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_287 P (ec27420_3653_1_367 P)

omit hy in
theorem ec27420_3653_1_380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_137 ec27420_3653_1_168) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_379 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec27420_3653_1_56 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec27420_3653_1_0 P) ec27420_3653_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1)

omit hy in
theorem ec27420_3653_1_381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.mul (Nat.succ (nat_lit 4)) ec27420_3653_1_199) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_235 P ec27420_3653_1_199 Bool.true (nat_lit 4) (ec27420_3653_1_380 P)

omit hy in
theorem ec27420_3653_1_386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_200 ec27420_3653_1_201) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_258 P (ec27420_3653_1_381 P)

omit hy in
theorem ec27420_3653_1_387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) ec27420_3653_1_221 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_214 ec27420_3653_1_221) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_238 P ec27420_3653_1_214 ec27420_3653_1_221 Bool.true Bool.true (ec27420_3653_1_386 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


