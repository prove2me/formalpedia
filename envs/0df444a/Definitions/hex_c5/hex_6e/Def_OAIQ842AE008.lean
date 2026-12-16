-- Prove2me | Definitions.hex_c5.hex_6e.Def_OAIQ842AE008
-- name    : OAIQ842AE008
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T01:24:44.794579+00:00
-- url     : https://prove2.me/theorems/c56efd2b-f897-58d0-a8de-b0465b082c38
-- title:
--   Definitions bundle OAIQ842AE008 of the split of OpenAI, The abc conjecture
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 884 declarations of OpenAI's Lean: 884 definitions. The definitions and types are `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_465`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_468`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_471`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_475`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_481`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_482`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_484`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_486`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_488`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_489`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_490`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_494`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_497`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_499`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_503`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_504`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_505`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_506`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_512`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_517`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_518`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_519`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_522`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_525`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_526`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_529`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_533`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_535`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_538`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_540`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_548`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_625`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_628`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_632`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_635`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_642`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_646`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_658`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_806`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_850` and 844 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`ABC_Effective_Fold_CongruenceBridge`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/CongruenceBridge.lean).
--
--   **Imports.** It imports the bundle `OAIQ842AE019` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ842AE013`, `OAIQ842AE014` and `OAIQ842AE020`; the statements `OAI_NumberTheory_ABC_Effective_Fold_ec83087_4450_1_1432`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_1432_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5746_1_663`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5746_1_663_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Stage_fast`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.fast_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_bits_inj`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.bits_inj_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_word_easy`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.word_easy_q842`, `OAI_NumberTheory_Transcendence_Tensor_WireGeometry_PriceGeometry_assemblyStep` and `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assemblyStep_q842`; the proofs of `OAI_NumberTheory_ABC_Effective_Fold_card`, `OAI.NumberTheory.ABC.Effective.Fold.card_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_4450_1_1432`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_4450_1_1432_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_5746_1_663`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5746_1_663_q842`, `OAI_NumberTheory_ABC_Effective_Fold_initial_match`, `OAI.NumberTheory.ABC.Effective.Fold.initial_match_q842`, `OAI_NumberTheory_ABC_Effective_Fold_stable`, `OAI.NumberTheory.ABC.Effective.Fold.stable_q842`, `OAI_NumberTheory_ExtendedRiemannHypothesis_Price_Height_heightObstruction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.heightObstruction_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Host_verifier_fast`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.verifier_fast_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_PatchImpliesCompression_assemblyStep`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Stage_fast`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.fast_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_bits_inj`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.bits_inj_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_word_easy`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.word_easy_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_wt_easy`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.wt_easy_q842`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_assemblyStep`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.assemblyStep_q842`, `OAI_NumberTheory_Transcendence_Tensor_WireGeometry_PriceGeometry_assemblyStep` and `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assemblyStep_q842`.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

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
import Definitions.hex_b1.hex_3a.Def_OAIQ842AE019

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_CongruenceBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruence bridge for padded masks

For small masks `x` and `y` congruent modulo `ℓ^s`, write `x⁻¹ * y`
as a word with small shifts divisible by `ℓ` as in `IntegralWord`.
Each letter gives a Hermite move on a repeated box whose matrix
reduces to the identity. Conjugation by `IdTrip.rematch` removes the
node offsets and lets us compose the repairs using bounds on
individual shifts alone. This gives the padded version of the
congruence bridge in §9.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (log)
open BoxAux Hermite

/-! ## Batching and composition -/

/-! ## The padded list -/

section

variable {p : Params} {L : ℝ} {m ν : ℕ}

variable {P : PacketSys (G p.s ℤ)}
  (hL : p.X ^ 100 ≤ L) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
  (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν)

include hL hm fit

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_465 :
    Nat :=
  Nat.add ec83087_4450_1_257 ec83087_4450_1_326

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_468 :
    Nat :=
  Nat.add ec83087_4450_1_262 ec83087_4450_1_345

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_471 :
    Nat :=
  Nat.add ec83087_4450_1_295 ec83087_4450_1_342

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_475 :
    Nat :=
  ec83087_4450_1_15 ec83087_4450_1_436

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_481 :
    Nat :=
  Nat.add ec83087_4450_1_338 ec83087_4450_1_328

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_482 :
    Nat :=
  Nat.add ec83087_4450_1_368 ec83087_4450_1_267

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_484 :
    Nat :=
  Nat.add ec83087_4450_1_358 ec83087_4450_1_279

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_486 :
    Nat :=
  Nat.add ec83087_4450_1_296 ec83087_4450_1_365

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_488 :
    Nat :=
  ec83087_4450_1_15 ec83087_4450_1_461

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_489 :
    Nat :=
  ec83087_4450_1_3 ec83087_4450_1_456

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_490 :
    Nat :=
  ec83087_4450_1_6 ec83087_4450_1_465

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_494 :
    Nat :=
  Nat.add ec83087_4450_1_322 ec83087_4450_1_361

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_497 :
    Nat :=
  Nat.add ec83087_4450_1_327 ec83087_4450_1_360

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_499 :
    Nat :=
  Nat.add ec83087_4450_1_324 ec83087_4450_1_367

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_503 :
    Nat :=
  ec83087_4450_1_26 ec83087_4450_1_481

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_504 :
    Nat :=
  ec83087_4450_1_15 ec83087_4450_1_484

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_505 :
    Nat :=
  ec83087_4450_1_3 ec83087_4450_1_482

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_506 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec83087_4450_1_486

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_512 :
    Nat :=
  Nat.add ec83087_4450_1_330 ec83087_4450_1_381

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_517 :
    Nat :=
  ec83087_4450_1_26 ec83087_4450_1_497

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_518 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_169 ec83087_4450_1_442

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_519 :
    Nat :=
  ec83087_4450_1_39 ec83087_4450_1_499

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_522 :
    Nat :=
  Nat.add ec83087_4450_1_404 ec83087_4450_1_329

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_525 :
    Nat :=
  Nat.add ec83087_4450_1_370 ec83087_4450_1_388

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_526 :
    Nat :=
  Nat.add ec83087_4450_1_335 ec83087_4450_1_394

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_529 :
    Nat :=
  ec83087_4450_1_6 ec83087_4450_1_512

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_533 :
    Nat :=
  Nat.add ec83087_4450_1_468 ec83087_4450_1_190

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_535 :
    Nat :=
  Nat.add ec83087_4450_1_420 ec83087_4450_1_334

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_538 :
    Nat :=
  ec83087_4450_1_3 ec83087_4450_1_526

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_540 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4095)) ec83087_4450_1_522

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_548 :
    Nat :=
  Nat.add ec83087_4450_1_464 ec83087_4450_1_265

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_625 :
    Nat :=
  ec83087_4450_1_352 ec83087_4450_1_535

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_628 :
    Nat :=
  Nat.add ec83087_4450_1_525 ec83087_4450_1_363

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_632 :
    Nat :=
  Nat.add ec83087_4450_1_366 ec83087_4450_1_533

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_635 :
    Nat :=
  Nat.add ec83087_4450_1_529 ec83087_4450_1_375

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_642 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec83087_4450_1_628

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_646 :
    Nat :=
  Nat.add ec83087_4450_1_369 ec83087_4450_1_548

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_658 :
    Nat :=
  Nat.add ec83087_4450_1_389 ec83087_4450_1_540

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_806 :
    Nat :=
  Nat.add ec83087_4450_1_538 ec83087_4450_1_642

omit fit hm hL in
@[reducible] noncomputable def ec83087_4450_1_850 :
    Nat :=
  ec83087_4450_1_758 ec83087_4450_1_496

variable (hP : P.Strong p.σ.a p.q)
include hP

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_10 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_7

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec83087_5475_1_3

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_22 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5475_1_5 (OAI.NumberTheory.ABC.Effective.Params.k p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_23 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5475_1_5 (OAI.NumberTheory.ABC.Effective.Params.s p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_31 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_20

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_20

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_35 :
    Nat :=
  ec83087_5475_1_31 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_36 :
    Nat :=
  ec83087_5475_1_33 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_18

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_39 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_23 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_40 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_22 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_44 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec83087_5475_1_35

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_45 :
    Nat :=
  ec83087_5475_1_33 ec83087_5475_1_3

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_46 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5475_1_36

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_37

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_50 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) (nat_lit 1) ec83087_5475_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 69267669445663338253178485716))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_52 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec83087_5475_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_47

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_55 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec83087_5475_1_46

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_53

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_59 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5475_1_54 (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_56

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_60

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_64 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5475_1_54 (ec83087_5475_1_23 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_68 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5475_1_59 p ec83087_5475_1_21

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_69 :
    Nat :=
  Nat.add ec83087_5475_1_44 ec83087_5475_1_45

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_71 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5475_1_59 p ec83087_5475_1_24

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_63

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_76 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec83087_5475_1_68 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_77 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_7 ec83087_5475_1_16 ec83087_5475_1_50

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_73

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_80 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_68 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_81 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_71 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_83 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5475_1_0 (ec83087_5475_1_71 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_84 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5475_1_54 (ec83087_5475_1_22 p) ec83087_5475_1_19

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_85 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5475_1_64 p ec83087_5475_1_25

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_86 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_76 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_87 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5475_1_64 p ec83087_5475_1_26

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_79

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_90 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec83087_5475_1_87 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_92 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec83087_5475_1_84 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_93 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_84 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_94 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_83 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_95 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_87 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_96 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_85 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_89

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_98 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_92 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_99 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_90 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_97

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_100

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_101

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_103

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_105 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec83087_5475_1_28 (ec83087_5475_1_71 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_106 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5475_1_38 ec83087_5475_1_28 (ec83087_5475_1_83 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_104

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_109 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_106 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_107

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_110

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_112

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_113

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_114

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_115

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_118 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_18) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_18 (ec83087_5475_1_80 p) ec83087_5475_1_77

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_119 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5475_1_38 ec83087_5475_1_70 (ec83087_5475_1_85 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_117

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_121 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_119 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_122 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5475_1_54 (ec83087_5475_1_105 p) ec83087_5475_1_25

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_120

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_124 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec83087_5475_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec83087_5475_1_3 ec83087_5475_1_108 ec83087_5475_1_52

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_125 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_122 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_123

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_127 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5475_1_0 (ec83087_5475_1_122 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_126

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_129 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_127 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_128

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_131 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_5475_1_20 ec83087_5475_1_124

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_130

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_134

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_136

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_137

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_138

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_140 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5475_1_139

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_141 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5475_1_139

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_142 :
    Nat :=
  ec83087_5475_1_141 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_143 :
    Nat :=
  ec83087_5475_1_140 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_144 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_5475_1_143

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_145 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5475_1_143

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_146 :
    Nat :=
  Nat.mul (nat_lit 69) ec83087_5475_1_142

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_147 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_7

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_148 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_7

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_149 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_18

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_150 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_18

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_151 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4940419847938632391536841028)) ec83087_5475_1_145

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_152 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5475_1_150

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_153 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_37

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_154 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_37

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_155 :
    Nat :=
  Nat.mul (nat_lit 594) ec83087_5475_1_153

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_156 :
    Nat :=
  Nat.mul (nat_lit 406) ec83087_5475_1_154

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_157 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_47

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_158 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_5475_1_154

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_159 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_47

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_160 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_37) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_37 ec83087_5475_1_82 (ec83087_5475_1_118 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_161 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_53

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_162 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_53

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_163 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5475_1_159

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_164 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_5475_1_161

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_165 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_56

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_166 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5475_1_162

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_167 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_56

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_168 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_5475_1_167

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_169 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_60

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_170 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_60

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_171 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_63

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_172 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_63

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_173 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_73

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_174 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_73

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_175 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_79

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_176 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_79

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_177 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_89

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_178 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_89

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_179 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_97

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_180 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_97

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_181 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_100

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_182 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_100

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_183 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_101

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_184 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_101

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_185 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_103

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_186 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_103

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_187 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_104

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_188 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_104

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_189 :
    Nat :=
  Nat.mul (nat_lit 20) ec83087_5475_1_188

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_190 :
    Nat :=
  Nat.mul (nat_lit 80) ec83087_5475_1_187

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_191 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_107

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_192 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_107

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_193 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_110

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_194 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_110

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_195 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_112

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_196 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_112

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_197 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_5475_1_196

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_198 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_113

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_199 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5475_1_38 (ec83087_5475_1_119 p) (ec83087_5475_1_127 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_200 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_113

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_201 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_5475_1_195

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_202 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5475_1_199 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_203 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_114

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_204 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_114

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_205 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_115

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_206 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_115

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_207 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_117

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_208 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_117

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_209 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_120

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_210 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_120

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_211 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_123

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_212 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_123

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_213 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_126

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_214 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_126

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_215 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_128

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_216 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_128

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_217 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_130

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_218 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5475_1_215

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_219 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_130

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_220 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_47 (ec83087_5475_1_109 p) (ec83087_5475_1_160 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_221 :
    Nat :=
  Nat.mul (nat_lit 300) ec83087_5475_1_219

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_222 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_134

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_223 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_134

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_224 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5475_1_217

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_225 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_136

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_226 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5475_1_223

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_227 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_136

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_228 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_137

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_229 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_137

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_230 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_5475_1_227

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_231 :
    Nat :=
  ec83087_5475_1_140 ec83087_5475_1_138

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_232 :
    Nat :=
  ec83087_5475_1_141 ec83087_5475_1_138

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_233 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_53) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_53 ec83087_5475_1_11 (ec83087_5475_1_220 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_234 :
    Nat :=
  Nat.add ec83087_5475_1_146 ec83087_5475_1_158

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_235 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 71767357327933439999991040)) ec83087_5475_1_234

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_236 :
    Nat :=
  Nat.add ec83087_5475_1_153 ec83087_5475_1_162

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_237 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2161463938347171839999718399)) ec83087_5475_1_236

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_238 :
    Nat :=
  Nat.add ec83087_5475_1_168 ec83087_5475_1_156

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_239 :
    Nat :=
  Nat.add ec83087_5475_1_170 ec83087_5475_1_157

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_240 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_56) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_56 ec83087_5475_1_13 (ec83087_5475_1_233 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_241 :
    Nat :=
  Nat.add ec83087_5475_1_166 ec83087_5475_1_165

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_242 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49)) ec83087_5475_1_238

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_243 :
    Nat :=
  ec83087_5475_1_6 ec83087_5475_1_239

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_244 :
    Nat :=
  Nat.add ec83087_5475_1_182 ec83087_5475_1_144

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_246 :
    Nat :=
  Nat.add ec83087_5475_1_172 ec83087_5475_1_169

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_247 :
    Nat :=
  Nat.add ec83087_5475_1_186 ec83087_5475_1_144

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_248 :
    Nat :=
  ec83087_5475_1_6 ec83087_5475_1_246

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_249 :
    Nat :=
  Nat.add ec83087_5475_1_189 ec83087_5475_1_149

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_250 :
    Nat :=
  Nat.add ec83087_5475_1_174 ec83087_5475_1_175

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_251 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 838860799)) ec83087_5475_1_249

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_252 :
    Nat :=
  ec83087_5475_1_1 ec83087_5475_1_250

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_253 :
    Nat :=
  Nat.add ec83087_5475_1_164 ec83087_5475_1_193

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_254 :
    Nat :=
  Nat.add ec83087_5475_1_155 ec83087_5475_1_197

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_255 :
    Nat :=
  Nat.add ec83087_5475_1_210 ec83087_5475_1_144

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_256 :
    Nat :=
  Nat.add ec83087_5475_1_171 ec83087_5475_1_190

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_257 :
    Nat :=
  Nat.add ec83087_5475_1_181 ec83087_5475_1_179

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_258 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8443218509168639999998999)) ec83087_5475_1_254

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_259 :
    Nat :=
  ec83087_5475_1_8 ec83087_5475_1_257

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_260 :
    Nat :=
  ec83087_5475_1_6 ec83087_5475_1_256

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_261 :
    Nat :=
  Nat.add ec83087_5475_1_191 ec83087_5475_1_178

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_262 :
    Nat :=
  Nat.add ec83087_5475_1_185 ec83087_5475_1_183

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_263 :
    Nat :=
  ec83087_5475_1_4 ec83087_5475_1_261

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_264 :
    Nat :=
  Nat.add ec83087_5475_1_184 ec83087_5475_1_187

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_265 :
    Nat :=
  Nat.add ec83087_5475_1_176 ec83087_5475_1_198

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_266 :
    Nat :=
  ec83087_5475_1_2 ec83087_5475_1_262

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_267 :
    Nat :=
  ec83087_5475_1_2 ec83087_5475_1_264

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_268 :
    Nat :=
  ec83087_5475_1_1 ec83087_5475_1_265

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_269 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_60) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_60 (ec83087_5475_1_94 p) (ec83087_5475_1_240 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_270 :
    Nat :=
  Nat.add ec83087_5475_1_231 ec83087_5475_1_147

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_271 :
    Nat :=
  Nat.add ec83087_5475_1_214 ec83087_5475_1_173

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_272 :
    Nat :=
  Nat.add ec83087_5475_1_163 ec83087_5475_1_228

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_273 :
    Nat :=
  ec83087_5475_1_1 ec83087_5475_1_271

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_274 :
    Nat :=
  ec83087_5475_1_1 ec83087_5475_1_272

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_275 :
    Nat :=
  Nat.add ec83087_5475_1_201 ec83087_5475_1_194

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_276 :
    Nat :=
  Nat.add ec83087_5475_1_177 ec83087_5475_1_217

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_277 :
    Nat :=
  ec83087_5475_1_4 ec83087_5475_1_275

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_278 :
    Nat :=
  ec83087_5475_1_4 ec83087_5475_1_276

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_279 :
    Nat :=
  Nat.add ec83087_5475_1_180 ec83087_5475_1_225

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_280 :
    Nat :=
  Nat.add ec83087_5475_1_204 ec83087_5475_1_205

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_281 :
    Nat :=
  ec83087_5475_1_8 ec83087_5475_1_279

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_282 :
    Nat :=
  Nat.add ec83087_5475_1_209 ec83087_5475_1_207

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_283 :
    Nat :=
  Nat.add ec83087_5475_1_148 ec83087_5475_1_241

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_284 :
    Nat :=
  Nat.add ec83087_5475_1_208 ec83087_5475_1_212

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_285 :
    Nat :=
  ec83087_5475_1_1 ec83087_5475_1_282

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_286 :
    Nat :=
  ec83087_5475_1_1 ec83087_5475_1_283

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_287 :
    Nat :=
  ec83087_5475_1_1 ec83087_5475_1_284

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_288 :
    Nat :=
  Nat.add ec83087_5475_1_242 ec83087_5475_1_151

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_289 :
    Nat :=
  Nat.add ec83087_5475_1_211 ec83087_5475_1_213

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_290 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_63 (ec83087_5475_1_81 p) (ec83087_5475_1_269 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_291 :
    Nat :=
  ec83087_5475_1_1 ec83087_5475_1_289

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_292 :
    Nat :=
  Nat.add ec83087_5475_1_206 ec83087_5475_1_229

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_293 :
    Nat :=
  ec83087_5475_1_1 ec83087_5475_1_292

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_294 :
    Nat :=
  Nat.add ec83087_5475_1_221 ec83087_5475_1_216

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_295 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 720487979449057279999999)) ec83087_5475_1_294

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_296 :
    Nat :=
  Nat.add ec83087_5475_1_230 ec83087_5475_1_222

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_297 :
    Nat :=
  Nat.add ec83087_5475_1_232 ec83087_5475_1_224

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_298 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1099377410047999)) ec83087_5475_1_296

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_299 :
    Nat :=
  ec83087_5475_1_1 ec83087_5475_1_297

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_300 :
    Nat :=
  Nat.add ec83087_5475_1_152 ec83087_5475_1_255

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_301 :
    Nat :=
  ec83087_5475_1_1 ec83087_5475_1_300

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_302 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_73) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_73 (ec83087_5475_1_57 m ν j) (ec83087_5475_1_290 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_303 :
    Nat :=
  Nat.add ec83087_5475_1_253 ec83087_5475_1_192

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_304 :
    Nat :=
  Nat.add ec83087_5475_1_218 ec83087_5475_1_244

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_305 :
    Nat :=
  ec83087_5475_1_4 ec83087_5475_1_303

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_306 :
    Nat :=
  ec83087_5475_1_8 ec83087_5475_1_304

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_307 :
    Nat :=
  Nat.add ec83087_5475_1_226 ec83087_5475_1_247

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_308 :
    Nat :=
  ec83087_5475_1_2 ec83087_5475_1_307

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_309 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_79 (ec83087_5475_1_29 m) (ec83087_5475_1_302 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_310 :
    Nat :=
  Nat.add ec83087_5475_1_203 ec83087_5475_1_270

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_311 :
    Nat :=
  ec83087_5475_1_1 ec83087_5475_1_310

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_312 :
    Nat :=
  Nat.add ec83087_5475_1_243 ec83087_5475_1_237

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_313 :
    Nat :=
  Nat.add ec83087_5475_1_200 ec83087_5475_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_314 :
    Nat :=
  ec83087_5475_1_1 ec83087_5475_1_313

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_315 :
    Nat :=
  Nat.add ec83087_5475_1_235 ec83087_5475_1_259

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_316 :
    Nat :=
  Nat.add ec83087_5475_1_248 ec83087_5475_1_260

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_317 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_89) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_89 ec83087_5475_1_111 (ec83087_5475_1_309 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_318 :
    Nat :=
  Nat.add ec83087_5475_1_277 ec83087_5475_1_258

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_319 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_97 (ec83087_5475_1_99 p) (ec83087_5475_1_317 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_320 :
    Nat :=
  Nat.add ec83087_5475_1_293 ec83087_5475_1_251

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_321 :
    Nat :=
  Nat.add ec83087_5475_1_266 ec83087_5475_1_285

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_322 :
    Nat :=
  Nat.add ec83087_5475_1_267 ec83087_5475_1_287

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_323 :
    Nat :=
  Nat.add ec83087_5475_1_278 ec83087_5475_1_281

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_324 :
    Nat :=
  Nat.add ec83087_5475_1_273 ec83087_5475_1_291

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_325 :
    Nat :=
  Nat.add ec83087_5475_1_301 ec83087_5475_1_268

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_326 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_100) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_100 (ec83087_5475_1_87 p) (ec83087_5475_1_319 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_327 :
    Nat :=
  Nat.add ec83087_5475_1_299 ec83087_5475_1_274

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_328 :
    Nat :=
  Nat.add ec83087_5475_1_263 ec83087_5475_1_305

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_329 :
    Nat :=
  Nat.add ec83087_5475_1_252 ec83087_5475_1_311

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_330 :
    Nat :=
  Nat.add ec83087_5475_1_295 ec83087_5475_1_298

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_331 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_101 (ec83087_5475_1_98 p) (ec83087_5475_1_326 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_332 :
    Nat :=
  Nat.add ec83087_5475_1_286 ec83087_5475_1_312

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_333 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_103 (ec83087_5475_1_84 p) (ec83087_5475_1_331 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_334 :
    Nat :=
  Nat.add ec83087_5475_1_288 ec83087_5475_1_315

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_335 :
    Nat :=
  Nat.add ec83087_5475_1_306 ec83087_5475_1_308

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_336 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_104 (ec83087_5475_1_10 p) (ec83087_5475_1_333 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_337 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_107 ec83087_5475_1_12 (ec83087_5475_1_336 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_338 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_110 ec83087_5475_1_15 (ec83087_5475_1_337 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_339 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_112 ec83087_5475_1_14 (ec83087_5475_1_338 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_340 :
    Nat :=
  Nat.add ec83087_5475_1_314 ec83087_5475_1_329

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_341 :
    Nat :=
  Nat.add ec83087_5475_1_318 ec83087_5475_1_323

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_342 :
    Nat :=
  Nat.add ec83087_5475_1_316 ec83087_5475_1_328

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_343 :
    Nat :=
  Nat.add ec83087_5475_1_321 ec83087_5475_1_324

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_344 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_113 (ec83087_5475_1_202 p) (ec83087_5475_1_339 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_345 :
    Nat :=
  Nat.add ec83087_5475_1_330 ec83087_5475_1_320

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_346 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_114) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_114 (ec83087_5475_1_121 p) (ec83087_5475_1_344 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_347 :
    Nat :=
  Nat.add ec83087_5475_1_327 ec83087_5475_1_332

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_348 :
    Nat :=
  Nat.add ec83087_5475_1_322 ec83087_5475_1_335

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_349 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_115 (ec83087_5475_1_129 p) (ec83087_5475_1_346 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_350 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_117) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_117 (ec83087_5475_1_86 p) (ec83087_5475_1_349 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_351 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_120) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_120 (ec83087_5475_1_68 p) (ec83087_5475_1_350 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_352 :
    Nat :=
  Nat.add ec83087_5475_1_325 ec83087_5475_1_340

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_353 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_123) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_123 (ec83087_5475_1_75 m ν j) (ec83087_5475_1_351 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_354 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_126) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_126 (ec83087_5475_1_62 m ν j) (ec83087_5475_1_353 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_355 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_128 (ec83087_5475_1_95 p) (ec83087_5475_1_354 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_356 :
    Nat :=
  Nat.add ec83087_5475_1_334 ec83087_5475_1_343

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_357 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_130) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_130 (ec83087_5475_1_39 p) (ec83087_5475_1_355 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_359 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_134) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_134 (ec83087_5475_1_93 p) (ec83087_5475_1_357 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_360 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_136 (ec83087_5475_1_40 p) (ec83087_5475_1_359 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_361 :
    Nat :=
  Nat.add ec83087_5475_1_342 ec83087_5475_1_341

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_362 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_137) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_137 (ec83087_5475_1_125 p) (ec83087_5475_1_360 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_363 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 69267669445663338253178485716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 69267669445663338253178485716) ec83087_5475_1_138) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 69267669445663338253178485716) ec83087_5475_1_138 (ec83087_5475_1_96 p) (ec83087_5475_1_362 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_364 :
    OAI.NumberTheory.ABC.Effective.Params → (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 69267669445663338253178485716) ec83087_5475_1_139 (ec83087_5475_1_363 p m ν j)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_378 :
    Nat :=
  Nat.add ec83087_5475_1_345 ec83087_5475_1_347

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_380 :
    Nat :=
  Nat.add ec83087_5475_1_348 ec83087_5475_1_352

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_381 :
    Nat :=
  Nat.add ec83087_5475_1_356 ec83087_5475_1_378

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_382 :
    Nat :=
  Nat.add ec83087_5475_1_361 ec83087_5475_1_380

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_695 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → Real :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_58 m ν j

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_697 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → Real :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_51 m ν j

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5475_1_698 :
    (m ν : Nat) → OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν → Real :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec83087_5475_1_66 m ν j

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_14 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_20 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_24 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5746_1_0 (OAI.NumberTheory.ABC.Effective.Params.s p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_4

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec83087_5746_1_3

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_33 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5746_1_0 (OAI.NumberTheory.ABC.Effective.Params.k p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_32

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_38 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_32

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_26

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_42 :
    Nat :=
  ec83087_5746_1_35 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_43 :
    Nat :=
  ec83087_5746_1_38 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_44 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5746_1_33 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_45 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5746_1_24 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_41

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_50 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec83087_5746_1_42

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_51 :
    Nat :=
  ec83087_5746_1_38 ec83087_5746_1_3

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_52 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5746_1_43

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_53 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec83087_5746_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_49

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_55 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) (nat_lit 1) ec83087_5746_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2634217926055930883270312916))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_57 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec83087_5746_1_52

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_54

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_61 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5746_1_56 (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_60

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_64 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Nat :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @Subtype.val Nat (fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_65 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5746_1_56 (ec83087_5746_1_24 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_62

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_68 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5746_1_61 p ec83087_5746_1_34

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_69 :
    Nat :=
  Nat.add ec83087_5746_1_50 ec83087_5746_1_51

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_66

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_72 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5746_1_56 (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5746_1_25

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_73 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5746_1_61 p ec83087_5746_1_30

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_74 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_4 ec83087_5746_1_22 ec83087_5746_1_55

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_75 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_0 (ec83087_5746_1_64 p ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_76 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5746_1_68 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_70

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_78 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5746_1_73 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_79 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5746_1_72 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_81 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5746_1_65 p ec83087_5746_1_31

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_82 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5746_1_56 (ec83087_5746_1_33 p) ec83087_5746_1_27

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_83 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5746_1_6 (ec83087_5746_1_73 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_84 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5746_1_75 p ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_85 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5746_1_65 p ec83087_5746_1_29

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_87 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec83087_5746_1_82 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_77

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_90 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec83087_5746_1_85 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_92 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5746_1_85 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_93 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5746_1_83 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_94 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5746_1_81 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_95 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5746_1_82 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_88

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_97 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5746_1_90 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_98 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5746_1_87 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_96

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_99

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_102 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_26 ec83087_5746_1_19 ec83087_5746_1_74

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_101

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_103

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_105 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec83087_5746_1_36 (ec83087_5746_1_73 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_104

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_107 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5746_1_47 ec83087_5746_1_36 (ec83087_5746_1_83 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_109 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5746_1_107 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_106

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_110

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_112

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_113

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_114

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_115

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_117 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5746_1_47 ec83087_5746_1_67 (ec83087_5746_1_81 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_116

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_119 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5746_1_117 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_120 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5746_1_56 (ec83087_5746_1_105 p) ec83087_5746_1_31

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_118

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_122 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec83087_5746_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec83087_5746_1_3 ec83087_5746_1_108 ec83087_5746_1_53

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_123 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5746_1_120 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_121

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_125 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5746_1_6 (ec83087_5746_1_120 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_124

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_127 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5746_1_125 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_126

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_128

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_130 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_5746_1_32 ec83087_5746_1_122

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_134 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_41 ec83087_5746_1_80 ec83087_5746_1_102

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_129

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_135

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_137 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_138 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_139 :
    Nat :=
  ec83087_5746_1_138 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_140 :
    Nat :=
  ec83087_5746_1_137 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_141 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_4

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_142 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_5746_1_139

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_143 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_5746_1_139

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_144 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_4

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_145 :
    Nat :=
  Nat.mul (nat_lit 69) ec83087_5746_1_140

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_146 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_5746_1_144

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_147 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_26

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_148 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_26

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_149 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5746_1_141

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_150 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 187881917059319252123029828)) ec83087_5746_1_142

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_151 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_41

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_152 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_5746_1_148

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_153 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_41

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_154 :
    Nat :=
  Nat.mul (nat_lit 594) ec83087_5746_1_153

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_155 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_49

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_156 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_49

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_157 :
    Nat :=
  Nat.mul (nat_lit 406) ec83087_5746_1_151

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_158 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_5746_1_151

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_159 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_54

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_160 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_54

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_161 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_60

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_162 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_60

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_163 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_62

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_164 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_62

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_165 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_66

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_166 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_66

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_167 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_70

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_168 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_70

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_169 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_77

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_170 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_77

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_171 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_88

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_172 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_88

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_173 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_96

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_174 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_96

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_175 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_99

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_176 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_99

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_177 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_101

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_178 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_101

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_179 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_103

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_180 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_103

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_181 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_49 (ec83087_5746_1_93 p) ec83087_5746_1_134

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_182 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_5746_1_180

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_183 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_5746_1_179

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_184 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_104

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_185 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_104

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_186 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_106

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_187 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_106

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_188 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_110

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_189 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_110

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_190 :
    Nat :=
  Nat.mul (nat_lit 1000) ec83087_5746_1_187

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_191 :
    Nat :=
  Nat.mul (nat_lit 80) ec83087_5746_1_186

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_192 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_112

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_193 :
    Nat :=
  Nat.mul (nat_lit 50) ec83087_5746_1_188

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_194 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_112

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_195 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_113

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_196 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_113

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_197 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_114

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_198 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_114

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_199 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_115

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_200 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_115

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_201 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5746_1_47 (ec83087_5746_1_117 p) (ec83087_5746_1_125 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_202 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_116

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_203 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5746_1_201 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_204 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_116

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_205 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_118

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_206 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5746_1_204

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_207 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_118

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_208 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_121

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_209 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5746_1_205

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_210 :
    Nat :=
  Nat.mul (nat_lit 300) ec83087_5746_1_207

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_211 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_121

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_212 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_124

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_213 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5746_1_208

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_214 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_124

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_215 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_5746_1_212

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_216 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_126

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_217 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_126

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_218 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_128

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_219 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_128

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_220 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_129

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_221 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_129

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_222 :
    Nat :=
  ec83087_5746_1_138 ec83087_5746_1_135

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_223 :
    Nat :=
  ec83087_5746_1_137 ec83087_5746_1_135

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_224 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_5746_1_223

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_226 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_54 (ec83087_5746_1_78 p) (ec83087_5746_1_181 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_227 :
    Nat :=
  Nat.add ec83087_5746_1_149 ec83087_5746_1_147

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_228 :
    Nat :=
  Nat.add ec83087_5746_1_153 ec83087_5746_1_141

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_229 :
    Nat :=
  Nat.add ec83087_5746_1_145 ec83087_5746_1_158

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_230 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 82199489292533759999718399)) ec83087_5746_1_228

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_231 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2729279917916159999991040)) ec83087_5746_1_229

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_232 :
    Nat :=
  Nat.add ec83087_5746_1_152 ec83087_5746_1_157

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_233 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49)) ec83087_5746_1_232

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_234 :
    Nat :=
  Nat.add ec83087_5746_1_159 ec83087_5746_1_155

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_235 :
    Nat :=
  ec83087_5746_1_10 ec83087_5746_1_234

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_236 :
    Nat :=
  Nat.add ec83087_5746_1_169 ec83087_5746_1_143

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_237 :
    Nat :=
  Nat.add ec83087_5746_1_165 ec83087_5746_1_163

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_238 :
    Nat :=
  Nat.add ec83087_5746_1_146 ec83087_5746_1_175

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_239 :
    Nat :=
  Nat.add ec83087_5746_1_177 ec83087_5746_1_143

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_240 :
    Nat :=
  ec83087_5746_1_1 ec83087_5746_1_237

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_241 :
    Nat :=
  Nat.add ec83087_5746_1_174 ec83087_5746_1_162

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_243 :
    Nat :=
  Nat.add ec83087_5746_1_170 ec83087_5746_1_168

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_244 :
    Nat :=
  ec83087_5746_1_2 ec83087_5746_1_241

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_245 :
    Nat :=
  Nat.add ec83087_5746_1_154 ec83087_5746_1_183

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_246 :
    Nat :=
  ec83087_5746_1_8 ec83087_5746_1_243

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_247 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 321091755048959999998999)) ec83087_5746_1_245

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_248 :
    Nat :=
  Nat.add ec83087_5746_1_160 ec83087_5746_1_191

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_249 :
    Nat :=
  ec83087_5746_1_10 ec83087_5746_1_248

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_250 :
    Nat :=
  Nat.add ec83087_5746_1_178 ec83087_5746_1_171

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_251 :
    Nat :=
  Nat.add ec83087_5746_1_164 ec83087_5746_1_192

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_252 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_60) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_60 ec83087_5746_1_111 (ec83087_5746_1_226 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_253 :
    Nat :=
  ec83087_5746_1_7 ec83087_5746_1_250

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_254 :
    Nat :=
  ec83087_5746_1_1 ec83087_5746_1_251

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_255 :
    Nat :=
  Nat.add ec83087_5746_1_172 ec83087_5746_1_186

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_256 :
    Nat :=
  Nat.add ec83087_5746_1_182 ec83087_5746_1_176

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_257 :
    Nat :=
  ec83087_5746_1_7 ec83087_5746_1_255

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_258 :
    Nat :=
  Nat.add ec83087_5746_1_161 ec83087_5746_1_205

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_259 :
    Nat :=
  Nat.add ec83087_5746_1_200 ec83087_5746_1_166

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_260 :
    Nat :=
  ec83087_5746_1_2 ec83087_5746_1_256

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_261 :
    Nat :=
  ec83087_5746_1_1 ec83087_5746_1_259

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_262 :
    Nat :=
  ec83087_5746_1_2 ec83087_5746_1_258

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_263 :
    Nat :=
  Nat.add ec83087_5746_1_185 ec83087_5746_1_189

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_264 :
    Nat :=
  Nat.add ec83087_5746_1_156 ec83087_5746_1_222

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_265 :
    Nat :=
  Nat.add ec83087_5746_1_190 ec83087_5746_1_184

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_266 :
    Nat :=
  Nat.add ec83087_5746_1_167 ec83087_5746_1_214

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_267 :
    Nat :=
  ec83087_5746_1_10 ec83087_5746_1_264

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_268 :
    Nat :=
  ec83087_5746_1_5 ec83087_5746_1_265

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_269 :
    Nat :=
  ec83087_5746_1_5 ec83087_5746_1_263

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_270 :
    Nat :=
  ec83087_5746_1_8 ec83087_5746_1_266

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_271 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_62) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_62 (ec83087_5746_1_39 m) (ec83087_5746_1_252 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_272 :
    Nat :=
  Nat.add ec83087_5746_1_193 ec83087_5746_1_199

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_273 :
    Nat :=
  Nat.add ec83087_5746_1_196 ec83087_5746_1_197

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_274 :
    Nat :=
  ec83087_5746_1_1 ec83087_5746_1_272

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_275 :
    Nat :=
  Nat.add ec83087_5746_1_233 ec83087_5746_1_150

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_276 :
    Nat :=
  Nat.add ec83087_5746_1_198 ec83087_5746_1_216

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_277 :
    Nat :=
  Nat.add ec83087_5746_1_210 ec83087_5746_1_202

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_278 :
    Nat :=
  ec83087_5746_1_1 ec83087_5746_1_276

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_279 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 27399829764177919999999)) ec83087_5746_1_277

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_280 :
    Nat :=
  Nat.add ec83087_5746_1_215 ec83087_5746_1_211

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_281 :
    Nat :=
  Nat.add ec83087_5746_1_219 ec83087_5746_1_209

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_282 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 41808822271999)) ec83087_5746_1_280

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_283 :
    Nat :=
  ec83087_5746_1_1 ec83087_5746_1_281

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_284 :
    Nat :=
  Nat.add ec83087_5746_1_218 ec83087_5746_1_220

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_285 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_66) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_66 (ec83087_5746_1_84 p ℓ) (ec83087_5746_1_271 p m)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_286 :
    Nat :=
  Nat.add ec83087_5746_1_224 ec83087_5746_1_217

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_287 :
    Nat :=
  ec83087_5746_1_1 ec83087_5746_1_286

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_288 :
    Nat :=
  Nat.add ec83087_5746_1_238 ec83087_5746_1_173

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_289 :
    Nat :=
  ec83087_5746_1_2 ec83087_5746_1_288

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_290 :
    Nat :=
  Nat.add ec83087_5746_1_221 ec83087_5746_1_227

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_291 :
    Nat :=
  ec83087_5746_1_1 ec83087_5746_1_290

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_292 :
    Nat :=
  Nat.add ec83087_5746_1_206 ec83087_5746_1_236

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_293 :
    Nat :=
  ec83087_5746_1_8 ec83087_5746_1_292

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_294 :
    Nat :=
  Nat.add ec83087_5746_1_213 ec83087_5746_1_239

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_295 :
    Nat :=
  ec83087_5746_1_7 ec83087_5746_1_294

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_296 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_70) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_70 (ec83087_5746_1_97 p) (ec83087_5746_1_285 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_297 :
    Nat :=
  Nat.add ec83087_5746_1_194 ec83087_5746_1_273

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_298 :
    Nat :=
  ec83087_5746_1_1 ec83087_5746_1_297

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_299 :
    Nat :=
  Nat.add ec83087_5746_1_235 ec83087_5746_1_249

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_300 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_77) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_77 (ec83087_5746_1_85 p) (ec83087_5746_1_296 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_301 :
    Nat :=
  Nat.add ec83087_5746_1_267 ec83087_5746_1_230

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_302 :
    Nat :=
  Nat.add ec83087_5746_1_231 ec83087_5746_1_269

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_303 :
    Nat :=
  Nat.add ec83087_5746_1_195 ec83087_5746_1_284

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_304 :
    Nat :=
  ec83087_5746_1_1 ec83087_5746_1_303

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_305 :
    Nat :=
  Nat.add ec83087_5746_1_246 ec83087_5746_1_253

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_306 :
    Nat :=
  Nat.add ec83087_5746_1_261 ec83087_5746_1_240

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_307 :
    Nat :=
  Nat.add ec83087_5746_1_260 ec83087_5746_1_247

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_308 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_88) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_88 (ec83087_5746_1_98 p) (ec83087_5746_1_300 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_309 :
    Nat :=
  Nat.add ec83087_5746_1_262 ec83087_5746_1_270

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_310 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_96) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_96 ec83087_5746_1_15 (ec83087_5746_1_308 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_311 :
    Nat :=
  Nat.add ec83087_5746_1_268 ec83087_5746_1_274

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_312 :
    Nat :=
  Nat.add ec83087_5746_1_244 ec83087_5746_1_289

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_313 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_99) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_99 ec83087_5746_1_17 (ec83087_5746_1_310 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_314 :
    Nat :=
  Nat.add ec83087_5746_1_257 ec83087_5746_1_293

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_315 :
    Nat :=
  Nat.add ec83087_5746_1_279 ec83087_5746_1_282

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_316 :
    Nat :=
  Nat.add ec83087_5746_1_295 ec83087_5746_1_254

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_317 :
    Nat :=
  Nat.add ec83087_5746_1_278 ec83087_5746_1_283

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_318 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_101 (ec83087_5746_1_82 p) (ec83087_5746_1_313 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_319 :
    Nat :=
  Nat.add ec83087_5746_1_287 ec83087_5746_1_291

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_320 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_103 ec83087_5746_1_21 (ec83087_5746_1_318 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_321 :
    Nat :=
  Nat.add ec83087_5746_1_275 ec83087_5746_1_302

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_322 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_104 (ec83087_5746_1_76 p) (ec83087_5746_1_320 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_323 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_106) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_106 (ec83087_5746_1_14 p) (ec83087_5746_1_322 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_324 :
    Nat :=
  Nat.add ec83087_5746_1_298 ec83087_5746_1_304

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_325 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_110 (ec83087_5746_1_20 p) (ec83087_5746_1_323 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_326 :
    Nat :=
  Nat.add ec83087_5746_1_299 ec83087_5746_1_312

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_327 :
    Nat :=
  Nat.add ec83087_5746_1_307 ec83087_5746_1_309

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_328 :
    Nat :=
  Nat.add ec83087_5746_1_305 ec83087_5746_1_311

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_329 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_112 (ec83087_5746_1_203 p) (ec83087_5746_1_325 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_330 :
    Nat :=
  Nat.add ec83087_5746_1_319 ec83087_5746_1_301

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_331 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_113 (ec83087_5746_1_119 p) (ec83087_5746_1_329 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_332 :
    Nat :=
  Nat.add ec83087_5746_1_314 ec83087_5746_1_316

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_333 :
    Nat :=
  Nat.add ec83087_5746_1_315 ec83087_5746_1_317

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_334 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_114) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_114 (ec83087_5746_1_127 p) (ec83087_5746_1_331 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_335 :
    Nat :=
  Nat.add ec83087_5746_1_324 ec83087_5746_1_306

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_336 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_115 (ec83087_5746_1_79 p) (ec83087_5746_1_334 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_337 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_116 (ec83087_5746_1_92 p) (ec83087_5746_1_336 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_338 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_118) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_118 (ec83087_5746_1_45 p) (ec83087_5746_1_337 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_339 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_121 (ec83087_5746_1_95 p) (ec83087_5746_1_338 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_340 :
    Nat :=
  Nat.add ec83087_5746_1_321 ec83087_5746_1_328

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_341 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_124) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_124 (ec83087_5746_1_44 p) (ec83087_5746_1_339 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_342 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_126) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_126 (ec83087_5746_1_123 p) (ec83087_5746_1_341 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_343 :
    Nat :=
  Nat.add ec83087_5746_1_326 ec83087_5746_1_327

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_344 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_128 (ec83087_5746_1_94 p) (ec83087_5746_1_342 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_346 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_129) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_129 ec83087_5746_1_16 (ec83087_5746_1_344 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_347 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) ec83087_5746_1_135) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) ec83087_5746_1_135 (ec83087_5746_1_109 p) (ec83087_5746_1_346 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_348 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Nat → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_362 :
    Nat :=
  Nat.add ec83087_5746_1_333 ec83087_5746_1_330

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_364 :
    Nat :=
  Nat.add ec83087_5746_1_332 ec83087_5746_1_335

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_365 :
    Nat :=
  Nat.add ec83087_5746_1_340 ec83087_5746_1_362

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_366 :
    Nat :=
  Nat.add ec83087_5746_1_343 ec83087_5746_1_364

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_657 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_75 p ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5746_1_658 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → (@Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) → Nat :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_64 p ℓ

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688802989539368) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4753689895926958609367725668041490472) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11068046444225730970204) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464120) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_64 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064680004) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051583135748) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464200) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_86 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598536) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_93 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166988247302148) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31357860082525570714130158977024) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 179753369602640) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_104 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464280) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14602141493244828057612) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_152 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_157 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_159 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec83087_5791_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec83087_5791_1_85) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec83087_5791_1_85

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_161 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_5791_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec83087_5791_1_1

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_171 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_110 (OAI.NumberTheory.ABC.Effective.Params.q p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_5791_1_72

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14602141493244828057612) ec83087_5791_1_118

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166988247302148) ec83087_5791_1_94

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_180 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec83087_5791_1_31 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec83087_5791_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec83087_5791_1_31

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064680004) ec83087_5791_1_71

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec83087_5791_1_54

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 179753369602640) ec83087_5791_1_101

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec83087_5791_1_80

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4753689895926958609367725668041490472) ec83087_5791_1_8

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051583135748) ec83087_5791_1_75

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec83087_5791_1_126

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec83087_5791_1_79

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_201 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec83087_5791_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec83087_5791_1_134) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec83087_5791_1_134

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_205 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_110 (OAI.NumberTheory.ABC.Effective.Params.s p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688802989539368) ec83087_5791_1_3

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_5791_1_1

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec83087_5791_1_111

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464280) ec83087_5791_1_109

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec83087_5791_1_85

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598536) ec83087_5791_1_88

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec83087_5791_1_31

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464120) ec83087_5791_1_61

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464200) ec83087_5791_1_77

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_125

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_239 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec83087_5791_1_134

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_52

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_242 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11068046444225730970204) ec83087_5791_1_45

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_245 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec83087_5791_1_79 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec83087_5791_1_79) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec83087_5791_1_79

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_246 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_72 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_5791_1_72) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec83087_5791_1_72

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_248 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_110 (OAI.NumberTheory.ABC.Effective.Params.k p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_267 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_5791_1_157 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_273 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec83087_5791_1_157 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_281 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec83087_5791_1_152 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_282 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 150) (ec83087_5791_1_157 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_284 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec83087_5791_1_157 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_308 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_5791_1_152 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_317 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_172 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_5791_1_172) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec83087_5791_1_172

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_319 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 179753369602640) ec83087_5791_1_185

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_326 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464280) ec83087_5791_1_211

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_331 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec83087_5791_1_199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec83087_5791_1_199) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec83087_5791_1_199

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_334 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec83087_5791_1_226 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec83087_5791_1_226

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_336 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_5791_1_207

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_337 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec83087_5791_1_239 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec83087_5791_1_239

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_343 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec83087_5791_1_199

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_345 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11068046444225730970204) ec83087_5791_1_242

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_360 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4753689895926958609367725668041490472) ec83087_5791_1_191

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_362 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_363 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_248 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_364 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_240

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_366 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec83087_5791_1_188

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_372 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051583135748) ec83087_5791_1_192

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464120) ec83087_5791_1_229

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_383 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598536) ec83087_5791_1_219

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_385 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464200) ec83087_5791_1_232

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_392 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec83087_5791_1_172

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_396 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_233

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_398 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14602141493244828057612) ec83087_5791_1_173

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_402 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec83087_5791_1_212 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec83087_5791_1_212) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec83087_5791_1_212

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_404 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec83087_5791_1_195

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_406 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688802989539368) ec83087_5791_1_206

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_408 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064680004) ec83087_5791_1_182

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166988247302148) ec83087_5791_1_177

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_410 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_417 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec83087_5791_1_212

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_420 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_172 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_172

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec83087_5791_1_210

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_429 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec83087_5791_1_183

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_434 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_383

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_447 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_345

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_450 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_406

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_462 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_360

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_468 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_366

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_487 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_426

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_488 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_392

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_491 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_360

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_497 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_408

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_498 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_372

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_517 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_409

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_524 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_429

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_538 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_5791_1_410 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_541 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_364

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_543 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec83087_5791_1_417

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_557 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_392 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_568 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14602141493244828057612) ec83087_5791_1_398

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_570 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec83087_5791_1_104 ec83087_5791_1_146 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_573 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  ec83087_5791_1_93 ec83087_5791_1_153 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_581 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec83087_5791_1_343 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec83087_5791_1_343

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_605 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_5791_1_363 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_625 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 324) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 324) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 324) (nat_lit 1) (ec83087_5791_1_157 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 324))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_626 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464200) ec83087_5791_1_385

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_633 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec83087_5791_1_410 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_637 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 179753369602640) ec83087_5791_1_319

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_638 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec83087_5791_1_404

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_645 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_660 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_396

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_670 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) (nat_lit 1) ec83087_5791_1_156 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_687 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec83087_5791_1_417 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec83087_5791_1_417) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec83087_5791_1_417

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_696 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464120) ec83087_5791_1_376

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_705 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464280) ec83087_5791_1_326

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_706 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5791_1_410 p)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_707 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) (ec83087_5791_1_152 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_709 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_696

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_711 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_637

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_725 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_638

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_726 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_626

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_727 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_705

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_730 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_568

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_738 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1178031683006365700004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1178031683006365700004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1178031683006365700004) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1178031683006365700004))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_744 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_745 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 179753369602640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 179753369602640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 179753369602640) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 179753369602640))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_747 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956965944901293051578679308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051578679308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956965944901293051578679308) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 956965944901293051578679308))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_748 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23768448754279301208141808232672993280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23768448754279301208141808232672993280) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23768448754279301208141808232672993280) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23768448754279301208141808232672993280))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_749 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180688621548613905737599514169592395304960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180688621548613905737599514169592395304960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180688621548613905737599514169592395304960) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2180688621548613905737599514169592395304960))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_750 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688923270905876) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688923270905876) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 155768910509734579711761634688923270905876) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 155768910509734579711761634688923270905876))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_756 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598536) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598536) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532536598536) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7839465020631392678532536598536))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_762 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_766 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_772 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619392016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619392016) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619392016) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 221360928884514619392016))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_773 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec83087_5791_1_104 ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_774 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_776 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507110278097407865502092492780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507110278097407865502092492780) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507110278097407865502092492780) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14507110278097407865502092492780))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_782 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644701443563950080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644701443563950080) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644701443563950080) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 98085409592356419987663645644701443563950080))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_786 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec83087_5791_1_86 ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_788 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688923248623656) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688923248623656) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 155768910509734579711761634688923248623656) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 155768910509734579711761634688923248623656))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_790 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956965944901293051583135748) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051583135748) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956965944901293051583135748) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 956965944901293051583135748))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_798 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_799 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253555139048703932751046246412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253555139048703932751046246412) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253555139048703932751046246412) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7253555139048703932751046246412))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_800 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3534095049019097088016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3534095049019097088016) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3534095049019097088016) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3534095049019097088016))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_807 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2180764680584627599501775473256350867788480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2180764680584627599501775473256350867788480) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2180764680584627599501775473256350867788480) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2180764680584627599501775473256350867788480))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_808 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253554917687775048236426855004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917687775048236426855004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253554917687775048236426855004) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7253554917687775048236426855004))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_809 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72535551390487039327510462464200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72535551390487039327510462464200) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72535551390487039327510462464200))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_812 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_815 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72535551390487039327510462464120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464120) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72535551390487039327510462464120) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72535551390487039327510462464120))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_816 :
    Nat :=
  ec83087_5791_1_450 ec83087_5791_1_3

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_820 :
    Nat :=
  ec83087_5791_1_524 ec83087_5791_1_54

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_824 :
    Nat :=
  ec83087_5791_1_730 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_828 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1178031683010822148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1178031683010822148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1178031683010822148) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1178031683010822148))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_830 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4753689895926958609367725668041490472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4753689895926958609367725668041490472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4753689895926958609367725668041490472) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4753689895926958609367725668041490472))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_831 :
    Nat :=
  ec83087_5791_1_487 ec83087_5791_1_111

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_832 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688803011821588) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688803011821588) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 155768910509734579711761634688803011821588) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 155768910509734579711761634688803011821588))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_833 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31357860082525570714130163433476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31357860082525570714130163433476) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31357860082525570714130163433476) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 31357860082525570714130163433476))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_838 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598528) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532536598528) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7839465020631392678532536598528))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_839 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688923248623616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688923248623616) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 155768910509734579711761634688923248623616) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 155768910509734579711761634688923248623616))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_842 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_660

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_843 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11068046444225730970204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11068046444225730970204) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11068046444225730970204) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11068046444225730970204))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_844 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956965944901293051578679332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051578679332) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956965944901293051578679332) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 956965944901293051578679332))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_845 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17975337000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17975337000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17975337000004) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17975337000004))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_846 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4753689895926958609367725668037820456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4753689895926958609367725668037820456) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4753689895926958609367725668037820456) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4753689895926958609367725668037820456))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_853 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72535551390487039327510462464280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464280) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72535551390487039327510462464280) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72535551390487039327510462464280))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_854 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688802989539328) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688802989539328) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 155768910509734579711761634688802989539328) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 155768910509734579711761634688802989539328))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_855 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064680004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064680004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064680004) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064680004))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_856 :
    Nat :=
  ec83087_5791_1_711 (nat_lit 1)

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_860 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_862 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_869 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec83087_5791_1_543 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_5791_1_543

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_871 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 98085409592356419987663645644696289603194880))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_872 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115327369472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115327369472) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115327369472))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_873 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_541

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_879 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31357860082525570714130158977032) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31357860082525570714130158977032) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31357860082525570714130158977032) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 31357860082525570714130158977032))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_887 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532541054980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532541054980) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532541054980) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7839465020631392678532541054980))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_890 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 155768910509734579711761634688802989539368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 155768910509734579711761634688802989539368) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 155768910509734579711761634688802989539368) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 155768910509734579711761634688802989539368))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_891 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14602141493244828057612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14602141493244828057612) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14602141493244828057612) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14602141493244828057612))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_895 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6338253001141147008514342539257448800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6338253001141147008514342539257448800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6338253001141147008514342539257448800) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6338253001141147008514342539257448800))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_897 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_898 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_900 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206468004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468004) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206468004))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_901 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31357860082525570714130158977024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31357860082525570714130158977024) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31357860082525570714130158977024) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 31357860082525570714130158977024))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_903 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_914 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166988247302148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166988247302148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166988247302148) (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032784585166988247302148))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_921 :
    Nat :=
  ec83087_5791_1_498 ec83087_5791_1_75

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_950 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_86 (ec83087_5791_1_410 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1000 :
    Nat :=
  ec83087_5791_1_488 ec83087_5791_1_172

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1001 :
    Nat :=
  Nat.mul (nat_lit 7) ec83087_5791_1_856

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1002 :
    Nat :=
  Nat.mul (nat_lit 5) ec83087_5791_1_816

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1003 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7986198781437845230728071599436872923200) ec83087_5791_1_873

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1004 :
    Nat :=
  ec83087_5791_1_468 ec83087_5791_1_188

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1005 :
    Nat :=
  ec83087_5791_1_730 ec83087_5791_1_118

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1006 :
    Nat :=
  ec83087_5791_1_727 ec83087_5791_1_109

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1007 :
    Nat :=
  Nat.mul (nat_lit 594) ec83087_5791_1_831

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1008 :
    Nat :=
  ec83087_5791_1_725 ec83087_5791_1_126

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1009 :
    Nat :=
  ec83087_5791_1_462 ec83087_5791_1_191

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1010 :
    Nat :=
  Nat.mul (nat_lit 2767011611056432742400) ec83087_5791_1_824

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1011 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 998274847679730653841008949929406270800) ec83087_5791_1_842

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1012 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_5791_1_921

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1013 :
    Nat :=
  ec83087_5791_1_434 ec83087_5791_1_219

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1014 :
    Nat :=
  ec83087_5791_1_726 ec83087_5791_1_77

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1015 :
    Nat :=
  ec83087_5791_1_497 ec83087_5791_1_182

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1016 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec83087_5791_1_86 ec83087_5791_1_465 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1017 :
    Nat :=
  ec83087_5791_1_491 ec83087_5791_1_191

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1018 :
    Nat :=
  ec83087_5791_1_709 ec83087_5791_1_61

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1019 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_5791_1_820

omit fit hP hm hL in
@[reducible] noncomputable def ec83087_5791_1_1020 :
    Nat :=
  ec83087_5791_1_517 ec83087_5791_1_177

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end


