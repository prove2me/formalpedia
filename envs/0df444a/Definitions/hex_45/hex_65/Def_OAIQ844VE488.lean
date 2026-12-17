-- Prove2me | Definitions.hex_45.hex_65.Def_OAIQ844VE488
-- name    : OAIQ844VE488
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T02:19:33.08666+00:00
-- url     : https://prove2.me/theorems/45659f57-d2d4-51e1-9bc4-82522c11717d
-- title:
--   Definitions bundle OAIQ844VE488 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 163 declarations of OpenAI's Lean: 29 definitions and 134 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_205`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_209`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_236`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_243`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_276`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_279`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_282`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_313`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_327`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_349`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_359`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_362`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_366`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_378`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_381`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_394`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_395`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_403`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_407`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_416`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_431`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_561`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_583`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_596`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_635`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_657`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_747`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_782`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_976`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE484` and `OAIQ844VE485` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE492` and `OAIQ844VE493`.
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
import Definitions.hex_ec.hex_17.Def_OAIQ844VE484
import Definitions.hex_94.hex_f0.Def_OAIQ844VE485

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
@[reducible] noncomputable def ec85815_4452_1_205 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_166

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_209 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_166

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_236 :
    Nat :=
  ec85815_4452_1_205 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_243 :
    Nat :=
  ec85815_4452_1_209 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_276 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_261

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_279 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_261

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_282 :
    Nat :=
  Nat.mul (nat_lit 3519) ec85815_4452_1_236

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_313 :
    Nat :=
  ec85815_4452_1_276 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_327 :
    Nat :=
  ec85815_4452_1_279 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_349 :
    Nat :=
  ec85815_4452_1_276 ec85815_4452_1_18

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_359 :
    Nat :=
  ec85815_4452_1_279 ec85815_4452_1_18

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_362 :
    Nat :=
  ec85815_4452_1_209 ec85815_4452_1_81

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_366 :
    Nat :=
  Nat.mul (nat_lit 6400) ec85815_4452_1_327

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_378 :
    Nat :=
  ec85815_4452_1_279 ec85815_4452_1_87

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_381 :
    Nat :=
  Nat.mul (nat_lit 61479) ec85815_4452_1_349

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_394 :
    Nat :=
  ec85815_4452_1_276 ec85815_4452_1_87

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_395 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_4452_1_349

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_403 :
    Nat :=
  ec85815_4452_1_276 ec85815_4452_1_132

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_407 :
    Nat :=
  ec85815_4452_1_279 ec85815_4452_1_132

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_416 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_4452_1_407

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_431 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_4452_1_403

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_561 :
    Nat :=
  Nat.add ec85815_4452_1_381 ec85815_4452_1_366

omit hf hc in
theorem ec85815_4452_1_562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_4452_1_542 P))) (ec85815_4452_1_542 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_4452_1_542 P)).2

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_583 :
    Nat :=
  Nat.add ec85815_4452_1_431 ec85815_4452_1_313

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_596 :
    Nat :=
  ec85815_4452_1_5 ec85815_4452_1_561

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_635 :
    Nat :=
  Nat.add ec85815_4452_1_395 ec85815_4452_1_416

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_657 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec85815_4452_1_635

omit hf hc in
theorem ec85815_4452_1_679 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec85815_4452_1_148 ec85815_4452_1_577 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec85815_4452_1_148 ec85815_4452_1_577) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec85815_4452_1_148 ec85815_4452_1_577

omit hf hc in
theorem ec85815_4452_1_680 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec85815_4452_1_148 ec85815_4452_1_577 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec85815_4452_1_148 ec85815_4452_1_577) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec85815_4452_1_148 ec85815_4452_1_577

omit hf hc in
theorem ec85815_4452_1_683 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec85815_4452_1_148 ec85815_4452_1_577 ec85815_4452_1_148 ec85815_4452_1_577 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec85815_4452_1_148 ec85815_4452_1_577

omit hf hc in
theorem ec85815_4452_1_685 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec85815_4452_1_148 ec85815_4452_1_577 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec85815_4452_1_148 ec85815_4452_1_577 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec85815_4452_1_148 ec85815_4452_1_577

omit hf hc in
theorem ec85815_4452_1_693 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_4452_1_681 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_4452_1_681 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_4452_1_681

omit hf hc in
theorem ec85815_4452_1_695 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_681 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_681 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_4452_1_681

omit hf hc in
theorem ec85815_4452_1_701 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_681 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_681 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec85815_4452_1_681

omit hf hc in
theorem ec85815_4452_1_705 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_85 ec85815_4452_1_638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_4452_1_85 ec85815_4452_1_638) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_85 d) :=
  ec85815_4452_1_128 ec85815_4452_1_638

omit hf hc in
theorem ec85815_4452_1_706 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_85 ec85815_4452_1_638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_4452_1_85 ec85815_4452_1_638) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_85 d) :=
  ec85815_4452_1_157 ec85815_4452_1_638

omit hf hc in
theorem ec85815_4452_1_707 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_85 ec85815_4452_1_638 ec85815_4452_1_85 ec85815_4452_1_638 :=
  ec85815_4452_1_152 ec85815_4452_1_638

omit hf hc in
theorem ec85815_4452_1_723 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 (ec85815_4452_1_636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_4452_1_140 (ec85815_4452_1_636 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_140 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_262 (ec85815_4452_1_636 P)

omit hf hc in
theorem ec85815_4452_1_725 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 (ec85815_4452_1_636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_4452_1_140 (ec85815_4452_1_636 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_140 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_223 (ec85815_4452_1_636 P)

omit hf hc in
theorem ec85815_4452_1_727 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 (ec85815_4452_1_636 P) ec85815_4452_1_140 (ec85815_4452_1_636 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_233 (ec85815_4452_1_636 P)

omit hf hc in
theorem ec85815_4452_1_728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 (ec85815_4452_1_636 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 (ec85815_4452_1_636 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_228 (ec85815_4452_1_636 P)

omit hf hc in
theorem ec85815_4452_1_730 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec85815_4452_1_89 ec85815_4452_1_654 ec85815_4452_1_89 ec85815_4452_1_654 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec85815_4452_1_89 ec85815_4452_1_654

omit hf hc in
theorem ec85815_4452_1_733 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_726 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_726 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_4452_1_726 P)

omit hf hc in
theorem ec85815_4452_1_740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_726 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_726 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_4452_1_726 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_747 :
    Nat :=
  Nat.add ec85815_4452_1_583 ec85815_4452_1_378

omit hf hc in
theorem ec85815_4452_1_750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec85815_4452_1_71 (ec85815_4452_1_687 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec85815_4452_1_71 (ec85815_4452_1_687 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_71 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec85815_4452_1_71 (ec85815_4452_1_687 P)

omit hf hc in
theorem ec85815_4452_1_752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec85815_4452_1_71 (ec85815_4452_1_687 P) ec85815_4452_1_71 (ec85815_4452_1_687 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec85815_4452_1_71 (ec85815_4452_1_687 P)

omit hf hc in
theorem ec85815_4452_1_760 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec85815_4452_1_71 (ec85815_4452_1_687 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec85815_4452_1_71 (ec85815_4452_1_687 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_71 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec85815_4452_1_71 (ec85815_4452_1_687 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_782 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec85815_4452_1_747

omit hf hc in
theorem ec85815_4452_1_803 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec85815_4452_1_261 ec85815_4452_1_731 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec85815_4452_1_261 ec85815_4452_1_731 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec85815_4452_1_261 ec85815_4452_1_731

omit hf hc in
theorem ec85815_4452_1_807 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec85815_4452_1_261 ec85815_4452_1_731 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec85815_4452_1_261 ec85815_4452_1_731) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_261 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec85815_4452_1_261 ec85815_4452_1_731

omit hf hc in
theorem ec85815_4452_1_808 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec85815_4452_1_261 ec85815_4452_1_731 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec85815_4452_1_261 ec85815_4452_1_731) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_261 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec85815_4452_1_261 ec85815_4452_1_731

omit hf hc in
theorem ec85815_4452_1_810 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec85815_4452_1_261 ec85815_4452_1_731 ec85815_4452_1_261 ec85815_4452_1_731 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec85815_4452_1_261 ec85815_4452_1_731

omit hf hc in
theorem ec85815_4452_1_813 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_811 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_811 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec85815_4452_1_811

omit hf hc in
theorem ec85815_4452_1_814 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_811 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_811 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_4452_1_811 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_4452_1_811

omit hf hc in
theorem ec85815_4452_1_815 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_4452_1_811 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_4452_1_811 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_4452_1_811 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_4452_1_811

omit hf hc in
theorem ec85815_4452_1_817 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_811 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_811 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_4452_1_811

omit hf hc in
theorem ec85815_4452_1_818 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_4452_1_811 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_4452_1_811 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_4452_1_811

omit hf hc in
theorem ec85815_4452_1_822 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec85815_4452_1_146 ec85815_4452_1_769 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec85815_4452_1_146 ec85815_4452_1_769 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec85815_4452_1_146 ec85815_4452_1_769

omit hf hc in
theorem ec85815_4452_1_824 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec85815_4452_1_162 ec85815_4452_1_765 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec85815_4452_1_162 ec85815_4452_1_765) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_162 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec85815_4452_1_162 ec85815_4452_1_765

omit hf hc in
theorem ec85815_4452_1_825 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec85815_4452_1_162 ec85815_4452_1_765 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec85815_4452_1_162 ec85815_4452_1_765 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec85815_4452_1_162 ec85815_4452_1_765

omit hf hc in
theorem ec85815_4452_1_828 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec85815_4452_1_146 ec85815_4452_1_769 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec85815_4452_1_146 ec85815_4452_1_769) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_146 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec85815_4452_1_146 ec85815_4452_1_769

omit hf hc in
theorem ec85815_4452_1_829 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec85815_4452_1_146 ec85815_4452_1_769 ec85815_4452_1_146 ec85815_4452_1_769 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec85815_4452_1_146 ec85815_4452_1_769

omit hf hc in
theorem ec85815_4452_1_830 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec85815_4452_1_146 ec85815_4452_1_769 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec85815_4452_1_146 ec85815_4452_1_769) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_146 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec85815_4452_1_146 ec85815_4452_1_769

omit hf hc in
theorem ec85815_4452_1_833 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec85815_4452_1_162 ec85815_4452_1_765 ec85815_4452_1_162 ec85815_4452_1_765 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec85815_4452_1_162 ec85815_4452_1_765

omit hf hc in
theorem ec85815_4452_1_834 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec85815_4452_1_162 ec85815_4452_1_765 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec85815_4452_1_162 ec85815_4452_1_765) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_162 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec85815_4452_1_162 ec85815_4452_1_765

omit hf hc in
theorem ec85815_4452_1_838 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_835 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_835 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_4452_1_835

omit hf hc in
theorem ec85815_4452_1_839 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_820 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_820 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec85815_4452_1_820

omit hf hc in
theorem ec85815_4452_1_840 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_835 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_835 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec85815_4452_1_835

omit hf hc in
theorem ec85815_4452_1_842 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_820 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_820 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_4452_1_820

omit hf hc in
theorem ec85815_4452_1_845 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_4452_1_835 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_4452_1_835 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_4452_1_835

omit hf hc in
theorem ec85815_4452_1_848 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec85815_4452_1_166 (ec85815_4452_1_783 P) ec85815_4452_1_166 (ec85815_4452_1_783 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4531024) ec85815_4452_1_166 (ec85815_4452_1_783 P)

omit hf hc in
theorem ec85815_4452_1_849 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec85815_4452_1_166 (ec85815_4452_1_783 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec85815_4452_1_166 (ec85815_4452_1_783 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4531024) ec85815_4452_1_166 (ec85815_4452_1_783 P)

omit hf hc in
theorem ec85815_4452_1_871 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec85815_4452_1_542 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 3) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_4452_1_542 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_4452_1_420 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 3)))

omit hf hc in
theorem ec85815_4452_1_880 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 ec85815_4452_1_801 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 ec85815_4452_1_801 d t :=
  ec85815_4452_1_228 ec85815_4452_1_801

omit hf hc in
theorem ec85815_4452_1_883 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 ec85815_4452_1_801 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_4452_1_140 ec85815_4452_1_801) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_140 d) :=
  ec85815_4452_1_223 ec85815_4452_1_801

omit hf hc in
theorem ec85815_4452_1_885 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 ec85815_4452_1_801 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_4452_1_140 ec85815_4452_1_801) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_140 d) :=
  ec85815_4452_1_262 ec85815_4452_1_801

omit hf hc in
theorem ec85815_4452_1_887 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 ec85815_4452_1_801 ec85815_4452_1_140 ec85815_4452_1_801 :=
  ec85815_4452_1_233 ec85815_4452_1_801

omit hf hc in
theorem ec85815_4452_1_888 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_881 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_881 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_4452_1_881

omit hf hc in
theorem ec85815_4452_1_889 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_881 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_881 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec85815_4452_1_881

omit hf hc in
theorem ec85815_4452_1_899 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 (ec85815_4452_1_831 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_4452_1_140 (ec85815_4452_1_831 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_140 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_262 (ec85815_4452_1_831 P)

omit hf hc in
theorem ec85815_4452_1_900 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 (ec85815_4452_1_831 P) ec85815_4452_1_140 (ec85815_4452_1_831 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_233 (ec85815_4452_1_831 P)

omit hf hc in
theorem ec85815_4452_1_901 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 (ec85815_4452_1_831 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_4452_1_140 (ec85815_4452_1_831 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_140 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_223 (ec85815_4452_1_831 P)

omit hf hc in
theorem ec85815_4452_1_902 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 (ec85815_4452_1_831 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 (ec85815_4452_1_831 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_228 (ec85815_4452_1_831 P)

omit hf hc in
theorem ec85815_4452_1_903 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_898 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_898 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_4452_1_898 P)

omit hf hc in
theorem ec85815_4452_1_905 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_898 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_898 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_4452_1_898 P)

omit hf hc in
theorem ec85815_4452_1_943 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_811 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4452_1_111) ec85815_4452_1_349 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_811 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec85815_4452_1_111)) (Nat.mul n ec85815_4452_1_349) :=
  ec85815_4452_1_817 ec85815_4452_1_111 ec85815_4452_1_349

omit hf hc in
theorem ec85815_4452_1_954 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_137 (ec85815_4452_1_920 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_4452_1_137 (ec85815_4452_1_920 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_137 d) :=
  fun (m : Nat) ↦ ec85815_4452_1_273 (ec85815_4452_1_920 m)

omit hf hc in
theorem ec85815_4452_1_956 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_137 (ec85815_4452_1_920 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_4452_1_137 (ec85815_4452_1_920 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_137 d) :=
  fun (m : Nat) ↦ ec85815_4452_1_260 (ec85815_4452_1_920 m)

omit hf hc in
theorem ec85815_4452_1_958 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_137 (ec85815_4452_1_920 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_137 (ec85815_4452_1_920 m) d t :=
  fun (m : Nat) ↦ ec85815_4452_1_250 (ec85815_4452_1_920 m)

omit hf hc in
theorem ec85815_4452_1_960 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_137 (ec85815_4452_1_920 m) ec85815_4452_1_137 (ec85815_4452_1_920 m) :=
  fun (m : Nat) ↦ ec85815_4452_1_210 (ec85815_4452_1_920 m)

omit hf hc in
theorem ec85815_4452_1_965 :
    ∀ (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_963 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_963 m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_963 m) (Nat.add k l) (Bool.or s t) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4452_1_963 m)

omit hf hc in
theorem ec85815_4452_1_966 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_963 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4452_1_963 m)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_976 :
    Nat :=
  Nat.add ec85815_4452_1_596 ec85815_4452_1_782

omit hf hc in
theorem ec85815_4452_1_1014 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec85815_4452_1_214 (ec85815_4452_1_977 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec85815_4452_1_214 (ec85815_4452_1_977 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10725960) ec85815_4452_1_214 (ec85815_4452_1_977 P)

omit hf hc in
theorem ec85815_4452_1_1017 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec85815_4452_1_214 (ec85815_4452_1_977 P) ec85815_4452_1_214 (ec85815_4452_1_977 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10725960) ec85815_4452_1_214 (ec85815_4452_1_977 P)

omit hf hc in
theorem ec85815_4452_1_1018 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec85815_4452_1_214 (ec85815_4452_1_977 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec85815_4452_1_214 (ec85815_4452_1_977 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_214 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10725960) ec85815_4452_1_214 (ec85815_4452_1_977 P)

omit hf hc in
theorem ec85815_4452_1_1019 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec85815_4452_1_214 (ec85815_4452_1_977 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec85815_4452_1_214 (ec85815_4452_1_977 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_214 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10725960) ec85815_4452_1_214 (ec85815_4452_1_977 P)

omit hf hc in
theorem ec85815_4452_1_1021 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1016 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1016 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1016 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4452_1_1016 P)

omit hf hc in
theorem ec85815_4452_1_1022 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1016 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1016 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_4452_1_1016 P)

omit hf hc in
theorem ec85815_4452_1_1024 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1016 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1016 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_4452_1_1016 P)

omit hf hc in
theorem ec85815_4452_1_1025 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1016 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1016 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1016 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4452_1_1016 P)

omit hf hc in
theorem ec85815_4452_1_1026 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1016 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1016 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_4452_1_1016 P)

omit hf hc in
theorem ec85815_4452_1_1066 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_137 (ec85815_4452_1_1037 m t) ec85815_4452_1_137 (ec85815_4452_1_1037 m t) :=
  fun (m : Nat) (t : Int) ↦ ec85815_4452_1_210 (ec85815_4452_1_1037 m t)

omit hf hc in
theorem ec85815_4452_1_1067 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_137 (ec85815_4452_1_1037 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_4452_1_137 (ec85815_4452_1_1037 m t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_137 d) :=
  fun (m : Nat) (t : Int) ↦ ec85815_4452_1_273 (ec85815_4452_1_1037 m t)

omit hf hc in
theorem ec85815_4452_1_1069 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec85815_4452_1_148 ec85815_4452_1_577 ec85815_4452_1_63 ec85815_4452_1_439 :=
  ec85815_4452_1_685 ec85815_4452_1_63 ec85815_4452_1_61 ec85815_4452_1_439 ec85815_4452_1_683

omit hf hc in
theorem ec85815_4452_1_1070 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_137 (ec85815_4452_1_1037 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_4452_1_137 (ec85815_4452_1_1037 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_137 d) :=
  fun (m : Nat) (t : Int) ↦ ec85815_4452_1_260 (ec85815_4452_1_1037 m t)

omit hf hc in
theorem ec85815_4452_1_1071 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_137 (ec85815_4452_1_1037 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_137 (ec85815_4452_1_1037 m t) d t_1 :=
  fun (m : Nat) (t : Int) ↦ ec85815_4452_1_250 (ec85815_4452_1_1037 m t)

omit hf hc in
theorem ec85815_4452_1_1077 :
    ∀ (m : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1064 m t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1064 m t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1064 m t) (Nat.add k l) (Bool.or s t_1) :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4452_1_1064 m t)

omit hf hc in
theorem ec85815_4452_1_1078 :
    ∀ (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1064 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4452_1_1064 m t)

omit hf hc in
theorem ec85815_4452_1_1082 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_85 ec85815_4452_1_638 ec85815_4452_1_17 ec85815_4452_1_290 :=
  ec85815_4452_1_141 ec85815_4452_1_638 ec85815_4452_1_17 ec85815_4452_1_415 ec85815_4452_1_290 ec85815_4452_1_707

omit hf hc in
theorem ec85815_4452_1_1085 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 (ec85815_4452_1_636 P) ec85815_4452_1_65 (ec85815_4452_1_480 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_728 P ec85815_4452_1_65 (ec85815_4452_1_93 P) (ec85815_4452_1_480 P) (ec85815_4452_1_727 P)

omit hf hc in
theorem ec85815_4452_1_1087 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec85815_4452_1_89 ec85815_4452_1_654 ec85815_4452_1_45 ec85815_4452_1_284 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec85815_4452_1_89 ec85815_4452_1_654 ec85815_4452_1_45 ec85815_4452_1_455 ec85815_4452_1_284 ec85815_4452_1_730

omit hf hc in
theorem ec85815_4452_1_1097 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec85815_4452_1_71 (ec85815_4452_1_687 P) ec85815_4452_1_27 (ec85815_4452_1_156 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec85815_4452_1_71 (ec85815_4452_1_687 P) ec85815_4452_1_27 (ec85815_4452_1_542 P) (ec85815_4452_1_156 P) (ec85815_4452_1_752 P)

omit hf hc in
theorem ec85815_4452_1_1122 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec85815_4452_1_261 ec85815_4452_1_731 ec85815_4452_1_132 ec85815_4452_1_579 :=
  ec85815_4452_1_803 ec85815_4452_1_132 ec85815_4452_1_51 ec85815_4452_1_579 ec85815_4452_1_810

omit hf hc in
theorem ec85815_4452_1_1131 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec85815_4452_1_146 ec85815_4452_1_769 ec85815_4452_1_67 ec85815_4452_1_445 :=
  ec85815_4452_1_822 ec85815_4452_1_67 ec85815_4452_1_455 ec85815_4452_1_445 ec85815_4452_1_829

omit hf hc in
theorem ec85815_4452_1_1132 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec85815_4452_1_162 ec85815_4452_1_765 ec85815_4452_1_83 ec85815_4452_1_649 :=
  ec85815_4452_1_825 ec85815_4452_1_83 ec85815_4452_1_51 ec85815_4452_1_649 ec85815_4452_1_833

omit hf hc in
theorem ec85815_4452_1_1142 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec85815_4452_1_166 (ec85815_4452_1_783 P) ec85815_4452_1_81 (ec85815_4452_1_659 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_849 P ec85815_4452_1_81 (ec85815_4452_1_93 P) (ec85815_4452_1_659 P) (ec85815_4452_1_848 P)

omit hf hc in
theorem ec85815_4452_1_1145 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec85815_4452_1_148 ec85815_4452_1_577 ec85815_4452_1_36 ec85815_4452_1_231 :=
  ec85815_4452_1_685 ec85815_4452_1_36 ec85815_4452_1_111 ec85815_4452_1_231 ec85815_4452_1_1069

omit hf hc in
theorem ec85815_4452_1_1157 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 ec85815_4452_1_801 ec85815_4452_1_65 ec85815_4452_1_447 :=
  ec85815_4452_1_880 ec85815_4452_1_65 ec85815_4452_1_522 ec85815_4452_1_447 ec85815_4452_1_887

omit hf hc in
theorem ec85815_4452_1_1166 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 (ec85815_4452_1_636 P) ec85815_4452_1_39 ec85815_4452_1_320 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_728 P ec85815_4452_1_39 (ec85815_4452_1_171 P) ec85815_4452_1_320 (ec85815_4452_1_1085 P)

omit hf hc in
theorem ec85815_4452_1_1167 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 (ec85815_4452_1_831 P) ec85815_4452_1_65 (ec85815_4452_1_469 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_902 P ec85815_4452_1_65 ec85815_4452_1_522 (ec85815_4452_1_469 P) (ec85815_4452_1_900 P)

omit hf hc in
theorem ec85815_4452_1_1195 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_137 (ec85815_4452_1_920 m) ec85815_4452_1_85 (ec85815_4452_1_608 m) :=
  fun (m : Nat) ↦ ec85815_4452_1_958 m ec85815_4452_1_85 (ec85815_4452_1_569 m) (ec85815_4452_1_608 m) (ec85815_4452_1_960 m)

omit hf hc in
theorem ec85815_4452_1_1199 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec85815_4452_1_146 ec85815_4452_1_769 ec85815_4452_1_16 ec85815_4452_1_324 :=
  ec85815_4452_1_822 ec85815_4452_1_16 ec85815_4452_1_61 ec85815_4452_1_324 ec85815_4452_1_1131

omit hf hc in
theorem ec85815_4452_1_1200 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec85815_4452_1_261 ec85815_4452_1_731 ec85815_4452_1_87 ec85815_4452_1_441 :=
  ec85815_4452_1_803 ec85815_4452_1_87 ec85815_4452_1_52 ec85815_4452_1_441 ec85815_4452_1_1122

omit hf hc in
theorem ec85815_4452_1_1215 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec85815_4452_1_162 ec85815_4452_1_765 ec85815_4452_1_32 ec85815_4452_1_288 :=
  ec85815_4452_1_825 ec85815_4452_1_32 ec85815_4452_1_455 ec85815_4452_1_288 ec85815_4452_1_1132

omit hf hc in
theorem ec85815_4452_1_1220 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 ec85815_4452_1_801 ec85815_4452_1_39 ec85815_4452_1_320 :=
  ec85815_4452_1_880 ec85815_4452_1_39 ec85815_4452_1_52 ec85815_4452_1_320 ec85815_4452_1_1157

omit hf hc in
theorem ec85815_4452_1_1221 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec85815_4452_1_166 (ec85815_4452_1_783 P) ec85815_4452_1_47 ec85815_4452_1_289 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_849 P ec85815_4452_1_47 (ec85815_4452_1_462 P) ec85815_4452_1_289 (ec85815_4452_1_1142 P)

omit hf hc in
theorem ec85815_4452_1_1224 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec85815_4452_1_214 (ec85815_4452_1_977 P) ec85815_4452_1_170 ec85815_4452_1_793 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_1014 P ec85815_4452_1_170 (ec85815_4452_1_462 P) ec85815_4452_1_793 (ec85815_4452_1_1017 P)

omit hf hc in
theorem ec85815_4452_1_1227 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_4452_1_140 (ec85815_4452_1_831 P) ec85815_4452_1_39 (ec85815_4452_1_331 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_902 P ec85815_4452_1_39 ec85815_4452_1_111 (ec85815_4452_1_331 P) (ec85815_4452_1_1167 P)

omit hf hc in
theorem ec85815_4452_1_1238 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec85815_4452_1_261 ec85815_4452_1_731 ec85815_4452_1_18 ec85815_4452_1_226 :=
  ec85815_4452_1_803 ec85815_4452_1_18 ec85815_4452_1_111 ec85815_4452_1_226 ec85815_4452_1_1200

omit hf hc in
theorem ec85815_4452_1_1239 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec85815_4452_1_261 ec85815_4452_1_731) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4452_1_111) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_261 ec85815_4452_1_18) :=
  ec85815_4452_1_807 ec85815_4452_1_18 ec85815_4452_1_111 ec85815_4452_1_226 ec85815_4452_1_1200

omit hf hc in
theorem ec85815_4452_1_1257 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_137 (ec85815_4452_1_1037 m t) ec85815_4452_1_85 (ec85815_4452_1_879 m t) :=
  fun (m : Nat) (t : Int) ↦ ec85815_4452_1_1071 m t ec85815_4452_1_85 (ec85815_4452_1_569 m) (ec85815_4452_1_879 m t) (ec85815_4452_1_1066 m t)

omit hf hc in
theorem ec85815_4452_1_1264 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_137 (ec85815_4452_1_920 m) ec85815_4452_1_17 (ec85815_4452_1_227 m) :=
  fun (m : Nat) ↦ ec85815_4452_1_958 m ec85815_4452_1_17 ec85815_4452_1_415 (ec85815_4452_1_227 m) (ec85815_4452_1_1195 m)

omit hf hc in
theorem ec85815_4452_1_1270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339871371312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339871371312) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D) d t_1 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D)

omit hf hc in
theorem ec85815_4452_1_1271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339871371312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339871371312) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_456 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D)

omit hf hc in
theorem ec85815_4452_1_1272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339871371312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339871371312) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_456 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D)

omit hf hc in
theorem ec85815_4452_1_1274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1273 P m t D) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1273 P m t D) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1273 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_4452_1_1273 P m t D)

omit hf hc in
theorem ec85815_4452_1_1275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_4452_1_1273 P m t D)

omit hf hc in
theorem ec85815_4452_1_1277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) (Nat.add k l) (Bool.or s t_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4452_1_1273 P m t D)

omit hf hc in
theorem ec85815_4452_1_1279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1273 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1273 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_4452_1_1273 P m t D)

omit hf hc in
theorem ec85815_4452_1_1285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 726801716504156333752000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 726801716504156333752000) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D) d t_1 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D)

omit hf hc in
theorem ec85815_4452_1_1288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 726801716504156333752000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 726801716504156333752000) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_477 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D)

omit hf hc in
theorem ec85815_4452_1_1290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1289 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1289 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_4452_1_1289 P m t D)

omit hf hc in
theorem ec85815_4452_1_1291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.add k l) (Bool.or s t_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4452_1_1289 P m t D)

omit hf hc in
theorem ec85815_4452_1_1293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1289 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1289 P m t D) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4452_1_1289 P m t D)

omit hf hc in
theorem ec85815_4452_1_1294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1289 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1289 P m t D) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_4452_1_1289 P m t D)

omit hf hc in
theorem ec85815_4452_1_1295 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_4452_1_1289 P m t D)

omit hf hc in
theorem ec85815_4452_1_1297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1289 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1289 P m t D) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_4452_1_1289 P m t D)

omit hf hc in
theorem ec85815_4452_1_1302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec85815_4452_1_214 (ec85815_4452_1_977 P) ec85815_4452_1_77 ec85815_4452_1_491 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_1014 P ec85815_4452_1_77 ec85815_4452_1_455 ec85815_4452_1_491 (ec85815_4452_1_1224 P)

omit hf hc in
theorem ec85815_4452_1_1310 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_4452_1_137 (ec85815_4452_1_1037 m t) ec85815_4452_1_17 (ec85815_4452_1_784 m t) :=
  fun (m : Nat) (t : Int) ↦ ec85815_4452_1_1071 m t ec85815_4452_1_17 (ec85815_4452_1_207 t) (ec85815_4452_1_784 m t) (ec85815_4452_1_1257 m t)

omit hf hc in
theorem ec85815_4452_1_1315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec85815_4452_1_214 (ec85815_4452_1_977 P) ec85815_4452_1_28 ec85815_4452_1_312 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_1014 P ec85815_4452_1_28 ec85815_4452_1_204 ec85815_4452_1_312 (ec85815_4452_1_1302 P)

omit hf hc in
theorem ec85815_4452_1_1319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D)

omit hf hc in
theorem ec85815_4452_1_1320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667974379114800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667974379114800) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D) d t_1 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D)

omit hf hc in
theorem ec85815_4452_1_1323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_4452_1_1317 P m t D)

omit hf hc in
theorem ec85815_4452_1_1324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_4452_1_1317 P m t D)

omit hf hc in
theorem ec85815_4452_1_1325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add k l) (Bool.or s t_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4452_1_1317 P m t D)

omit hf hc in
theorem ec85815_4452_1_1326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_4452_1_1317 P m t D)

omit hf hc in
theorem ec85815_4452_1_1327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_4452_1_1317 P m t D)

omit hf hc in
theorem ec85815_4452_1_1328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_4452_1_1317 P m t D)

omit hf hc in
theorem ec85815_4452_1_1329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_4452_1_1317 P m t D)

omit hf hc in
theorem ec85815_4452_1_1330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_4452_1_1317 P m t D)

omit hf hc in
theorem ec85815_4452_1_1338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec85815_4452_1_214 (ec85815_4452_1_977 P)) ec85815_4452_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_214 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_1018 P (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec85815_4452_1_1315 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


