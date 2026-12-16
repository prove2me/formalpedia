-- Prove2me | Definitions.hex_3c.hex_9b.Def_OAIQ844VE302
-- name    : OAIQ844VE302
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:22:14.331291+00:00
-- url     : https://prove2.me/theorems/3c9b6814-422a-5aeb-bdd8-32536bde65b2
-- title:
--   Definitions bundle OAIQ844VE302 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 182 declarations of OpenAI's Lean: 123 definitions and 59 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_70`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_79`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_82`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1023`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1028`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1047`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1053`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1123`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1129`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1131`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1151`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1154`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1170`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1178`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1191`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1204`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1208`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1213`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1214`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1217`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1221`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1224`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1226`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1229`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1239`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1240`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1242`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1248`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1249`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1253`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1254`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1264`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1281`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1286`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1289`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1294`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1303`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1308`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1312`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1318` and 83 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE290`, `OAIQ844VE291` and `OAIQ844VE294` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE314`, `OAIQ844VE315`, `OAIQ844VE316`, `OAIQ844VE317`, `OAIQ844VE318`, `OAIQ844VE319` and `OAIQ844VE326`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_c1.hex_8c.Def_OAIQ844VE290
import Definitions.hex_51.hex_3a.Def_OAIQ844VE291
import Definitions.hex_5f.hex_26.Def_OAIQ844VE294

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correction of jet discrepancies

After digit substitution, split the discrepancy multipliers by the exponent
of the base slot. Adjust the coefficient at the threshold so that the
low-degree part vanishes at the target. Subtract that part times the
corresponding discrepancy factor. On jets the remainder has the full
prescribed factor by the splitting and the two-scale discrepancy identities.

The energy bounds are independent of the digit parameter `K`.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter

variable {B K H : ℝ}

namespace Augmented

variable (a : Augmented B K H) {p : ℕ} [Fact p.Prime]

/-! ## Digit substitution -/

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

section
variable {f : WP (Option a.ι) a.s (ZMod p)} (hf : Deg (wt p) (B * lastWeight p a.s) f)
include hf

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73929_4268_1_64

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_79 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) ec73929_4268_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_65) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec73929_4268_1_65

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_65

end

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Augmenting the seed label with short rows

Use all monomials up to the elimination degree bound to index the rows.
Adjoin the digit base `θ` and all row entries to the seed label. Each
monomial value is multiplied by the seed's auxiliary factor `b`, and
the congruences use the modulus `θ^L * d`.

We construct a target and small lifts satisfying these equations. The
bounds on row length give a degree saving relative to `θ^L * d` even
when `b` is large.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation

open Real (exp log)
open Fintype (card)
open OAI.NumberTheory.Transcendence.PolyAction

/-! ## Setting -/

variable {A D κ H c B K : ℝ} (S : SeedData A D κ H c)

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

include g

/-! ## Target -/

omit g in
@[reducible] noncomputable def ec27162_8072_1_317 :
    Nat :=
  ec27162_8072_1_280 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_321 :
    Nat :=
  ec27162_8072_1_270 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_380 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_365

omit g in
@[reducible] noncomputable def ec27162_8072_1_385 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_335

omit g in
@[reducible] noncomputable def ec27162_8072_1_387 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_350

omit g in
@[reducible] noncomputable def ec27162_8072_1_390 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_363

omit g in
@[reducible] noncomputable def ec27162_8072_1_399 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_365

omit g in
@[reducible] noncomputable def ec27162_8072_1_400 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_363

omit g in
@[reducible] noncomputable def ec27162_8072_1_411 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_367

omit g in
@[reducible] noncomputable def ec27162_8072_1_418 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_350

omit g in
@[reducible] noncomputable def ec27162_8072_1_440 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_367

omit g in
@[reducible] noncomputable def ec27162_8072_1_442 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_335

omit g in
@[reducible] noncomputable def ec27162_8072_1_448 :
    Nat :=
  ec27162_8072_1_399 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_480 :
    Nat :=
  ec27162_8072_1_411 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_498 :
    Nat :=
  ec27162_8072_1_387 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_505 :
    Nat :=
  ec27162_8072_1_440 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_508 :
    Nat :=
  ec27162_8072_1_442 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_512 :
    Nat :=
  ec27162_8072_1_385 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_524 :
    Nat :=
  ec27162_8072_1_400 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_531 :
    Nat :=
  ec27162_8072_1_380 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_544 :
    Nat :=
  ec27162_8072_1_418 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_546 :
    Nat :=
  ec27162_8072_1_408 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_634 :
    Nat :=
  Nat.mul (nat_lit 164930560) ec27162_8072_1_448

omit g in
@[reducible] noncomputable def ec27162_8072_1_646 :
    Nat :=
  ec27162_8072_1_440 ec27162_8072_1_101

omit g in
@[reducible] noncomputable def ec27162_8072_1_652 :
    Nat :=
  Nat.mul (nat_lit 5865) ec27162_8072_1_546

omit g in
@[reducible] noncomputable def ec27162_8072_1_671 :
    Nat :=
  Nat.mul (nat_lit 8246528) ec27162_8072_1_524

omit g in
@[reducible] noncomputable def ec27162_8072_1_678 :
    Nat :=
  ec27162_8072_1_597 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_689 :
    Nat :=
  ec27162_8072_1_442 ec27162_8072_1_31

omit g in
@[reducible] noncomputable def ec27162_8072_1_701 :
    Nat :=
  ec27162_8072_1_380 ec27162_8072_1_28

omit g in
@[reducible] noncomputable def ec27162_8072_1_707 :
    Nat :=
  ec27162_8072_1_387 ec27162_8072_1_45

omit g in
@[reducible] noncomputable def ec27162_8072_1_713 :
    Nat :=
  ec27162_8072_1_433 ec27162_8072_1_65

omit g in
@[reducible] noncomputable def ec27162_8072_1_716 :
    Nat :=
  ec27162_8072_1_395 ec27162_8072_1_16

omit g in
@[reducible] noncomputable def ec27162_8072_1_732 :
    Nat :=
  Nat.mul (nat_lit 10808888131584) ec27162_8072_1_508

omit g in
@[reducible] noncomputable def ec27162_8072_1_734 :
    Nat :=
  ec27162_8072_1_400 ec27162_8072_1_91

omit g in
@[reducible] noncomputable def ec27162_8072_1_742 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec27162_8072_1_531

omit g in
@[reducible] noncomputable def ec27162_8072_1_744 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec27162_8072_1_505

omit g in
@[reducible] noncomputable def ec27162_8072_1_755 :
    Nat :=
  ec27162_8072_1_390 ec27162_8072_1_91

omit g in
@[reducible] noncomputable def ec27162_8072_1_756 :
    Nat :=
  ec27162_8072_1_385 ec27162_8072_1_31

omit g in
@[reducible] noncomputable def ec27162_8072_1_758 :
    Nat :=
  Nat.mul (nat_lit 52693) ec27162_8072_1_480

omit g in
@[reducible] noncomputable def ec27162_8072_1_808 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_8072_1_743

omit g in
@[reducible] noncomputable def ec27162_8072_1_810 :
    Nat :=
  ec27162_8072_1_385 ec27162_8072_1_175

omit g in
@[reducible] noncomputable def ec27162_8072_1_824 :
    Nat :=
  Nat.mul (nat_lit 5) ec27162_8072_1_755

omit g in
@[reducible] noncomputable def ec27162_8072_1_852 :
    Nat :=
  ec27162_8072_1_418 ec27162_8072_1_207

omit g in
@[reducible] noncomputable def ec27162_8072_1_872 :
    Nat :=
  ec27162_8072_1_380 ec27162_8072_1_190

omit g in
@[reducible] noncomputable def ec27162_8072_1_874 :
    Nat :=
  ec27162_8072_1_399 ec27162_8072_1_190

omit g in
@[reducible] noncomputable def ec27162_8072_1_885 :
    Nat :=
  ec27162_8072_1_440 ec27162_8072_1_200

omit g in
@[reducible] noncomputable def ec27162_8072_1_894 :
    Nat :=
  ec27162_8072_1_390 ec27162_8072_1_165

omit g in
@[reducible] noncomputable def ec27162_8072_1_908 :
    Nat :=
  Nat.mul (nat_lit 5865) ec27162_8072_1_678

omit g in
@[reducible] noncomputable def ec27162_8072_1_910 :
    Nat :=
  ec27162_8072_1_411 ec27162_8072_1_200

omit g in
@[reducible] noncomputable def ec27162_8072_1_921 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_734

omit g in
@[reducible] noncomputable def ec27162_8072_1_926 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_8072_1_716

omit g in
@[reducible] noncomputable def ec27162_8072_1_951 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_8072_1_910

omit g in
@[reducible] noncomputable def ec27162_8072_1_953 :
    Nat :=
  Nat.mul (nat_lit 1280) ec27162_8072_1_885

omit g in
@[reducible] noncomputable def ec27162_8072_1_984 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_8072_1_874

omit g in
@[reducible] noncomputable def ec27162_8072_1_1023 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_963

omit g in
@[reducible] noncomputable def ec27162_8072_1_1028 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_963

omit g in
@[reducible] noncomputable def ec27162_8072_1_1047 :
    Nat :=
  ec27162_8072_1_1023 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1053 :
    Nat :=
  ec27162_8072_1_1028 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1123 :
    Nat :=
  ec27162_8072_1_1028 ec27162_8072_1_70

omit g in
@[reducible] noncomputable def ec27162_8072_1_1129 :
    Nat :=
  Nat.mul (nat_lit 70) ec27162_8072_1_1047

omit g in
@[reducible] noncomputable def ec27162_8072_1_1131 :
    Nat :=
  Nat.mul (nat_lit 288230376151711744) ec27162_8072_1_1053

omit g in
@[reducible] noncomputable def ec27162_8072_1_1151 :
    Nat :=
  ec27162_8072_1_1023 ec27162_8072_1_70

omit g in
@[reducible] noncomputable def ec27162_8072_1_1154 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_8072_1_1047

omit g in
@[reducible] noncomputable def ec27162_8072_1_1170 :
    Nat :=
  ec27162_8072_1_1023 ec27162_8072_1_169

omit g in
@[reducible] noncomputable def ec27162_8072_1_1178 :
    Nat :=
  ec27162_8072_1_1028 ec27162_8072_1_169

omit g in
@[reducible] noncomputable def ec27162_8072_1_1191 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2853480723901946265529)) ec27162_8072_1_1154

omit g in
@[reducible] noncomputable def ec27162_8072_1_1204 :
    Nat :=
  ec27162_8072_1_1028 ec27162_8072_1_347

omit g in
@[reducible] noncomputable def ec27162_8072_1_1208 :
    Nat :=
  ec27162_8072_1_1023 ec27162_8072_1_347

omit g in
@[reducible] noncomputable def ec27162_8072_1_1213 :
    Nat :=
  Nat.add ec27162_8072_1_512 ec27162_8072_1_810

omit g in
@[reducible] noncomputable def ec27162_8072_1_1214 :
    Nat :=
  Nat.add ec27162_8072_1_732 ec27162_8072_1_756

omit g in
@[reducible] noncomputable def ec27162_8072_1_1217 :
    Nat :=
  Nat.add ec27162_8072_1_646 ec27162_8072_1_744

omit g in
@[reducible] noncomputable def ec27162_8072_1_1221 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_1178

omit g in
@[reducible] noncomputable def ec27162_8072_1_1224 :
    Nat :=
  Nat.add ec27162_8072_1_498 ec27162_8072_1_852

omit g in
@[reducible] noncomputable def ec27162_8072_1_1226 :
    Nat :=
  Nat.add ec27162_8072_1_544 ec27162_8072_1_852

omit g in
@[reducible] noncomputable def ec27162_8072_1_1229 :
    Nat :=
  Nat.add ec27162_8072_1_701 ec27162_8072_1_742

omit g in
@[reducible] noncomputable def ec27162_8072_1_1239 :
    Nat :=
  ec27162_8072_1_768 ec27162_8072_1_808

omit g in
@[reducible] noncomputable def ec27162_8072_1_1240 :
    Nat :=
  Nat.add ec27162_8072_1_671 ec27162_8072_1_824

omit g in
@[reducible] noncomputable def ec27162_8072_1_1242 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_1204

omit g in
@[reducible] noncomputable def ec27162_8072_1_1248 :
    Nat :=
  Nat.mul (nat_lit 1) ec27162_8072_1_1208

omit g in
@[reducible] noncomputable def ec27162_8072_1_1249 :
    Nat :=
  ec27162_8072_1_1023 ec27162_8072_1_455

omit g in
@[reducible] noncomputable def ec27162_8072_1_1253 :
    Nat :=
  Nat.add ec27162_8072_1_716 ec27162_8072_1_918

omit g in
@[reducible] noncomputable def ec27162_8072_1_1254 :
    Nat :=
  ec27162_8072_1_1028 ec27162_8072_1_455

omit g in
@[reducible] noncomputable def ec27162_8072_1_1264 :
    Nat :=
  Nat.add ec27162_8072_1_634 ec27162_8072_1_872

omit g in
@[reducible] noncomputable def ec27162_8072_1_1281 :
    Nat :=
  ec27162_8072_1_1028 ec27162_8072_1_703

omit g in
@[reducible] noncomputable def ec27162_8072_1_1286 :
    Nat :=
  Nat.add ec27162_8072_1_758 ec27162_8072_1_953

omit g in
@[reducible] noncomputable def ec27162_8072_1_1289 :
    Nat :=
  Nat.add ec27162_8072_1_921 ec27162_8072_1_894

omit g in
@[reducible] noncomputable def ec27162_8072_1_1294 :
    Nat :=
  ec27162_8072_1_1023 ec27162_8072_1_703

omit g in
@[reducible] noncomputable def ec27162_8072_1_1303 :
    Nat :=
  ec27162_8072_1_88 ec27162_8072_1_1253

omit g in
@[reducible] noncomputable def ec27162_8072_1_1308 :
    Nat :=
  ec27162_8072_1_92 ec27162_8072_1_1264

omit g in
@[reducible] noncomputable def ec27162_8072_1_1312 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_1240

omit g in
@[reducible] noncomputable def ec27162_8072_1_1318 :
    Nat :=
  ec27162_8072_1_1023 ec27162_8072_1_854

omit g in
@[reducible] noncomputable def ec27162_8072_1_1328 :
    Nat :=
  ec27162_8072_1_1028 ec27162_8072_1_854

omit g in
@[reducible] noncomputable def ec27162_8072_1_1345 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec27162_8072_1_1289

omit g in
@[reducible] noncomputable def ec27162_8072_1_1355 :
    Nat :=
  ec27162_8072_1_92 ec27162_8072_1_1286

omit g in
@[reducible] noncomputable def ec27162_8072_1_1465 :
    Nat :=
  Nat.add ec27162_8072_1_707 ec27162_8072_1_1226

omit g in
@[reducible] noncomputable def ec27162_8072_1_1475 :
    Nat :=
  Nat.add ec27162_8072_1_689 ec27162_8072_1_1213

omit g in
theorem ec27162_8072_1_1538 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_1325 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_1325 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_290 d) :=
  fun (B K : Real) ↦ ec27162_8072_1_514 (ec27162_8072_1_1325 B K)

omit g in
theorem ec27162_8072_1_1540 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_1319 H K) ec27162_8072_1_290 (ec27162_8072_1_1319 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_486 (ec27162_8072_1_1319 H K)

omit g in
theorem ec27162_8072_1_1546 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_1319 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_1319 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_290 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_509 (ec27162_8072_1_1319 H K)

omit g in
theorem ec27162_8072_1_1547 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_1319 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_1319 H K) d t :=
  fun (H K : Real) ↦ ec27162_8072_1_511 (ec27162_8072_1_1319 H K)

omit g in
theorem ec27162_8072_1_1550 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_1319 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_1319 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_290 d) :=
  fun (H K : Real) ↦ ec27162_8072_1_514 (ec27162_8072_1_1319 H K)

omit g in
theorem ec27162_8072_1_1552 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_1325 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_1325 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_290 d) :=
  fun (B K : Real) ↦ ec27162_8072_1_509 (ec27162_8072_1_1325 B K)

omit g in
theorem ec27162_8072_1_1555 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1545 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1545 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_1545 B K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1558 :
    Nat :=
  Nat.add ec27162_8072_1_984 ec27162_8072_1_1229

omit g in
@[reducible] noncomputable def ec27162_8072_1_1559 :
    Nat :=
  Nat.add ec27162_8072_1_951 ec27162_8072_1_1217

omit g in
theorem ec27162_8072_1_1573 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1551 H K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1551 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_1551 H K)

omit g in
theorem ec27162_8072_1_1574 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1551 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1551 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_1551 H K)

omit g in
theorem ec27162_8072_1_1598 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec27162_8072_1_328 ec27162_8072_1_1361 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec27162_8072_1_328 ec27162_8072_1_1361 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1382920) ec27162_8072_1_328 ec27162_8072_1_1361

omit g in
theorem ec27162_8072_1_1600 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec27162_8072_1_328 ec27162_8072_1_1361 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec27162_8072_1_328 ec27162_8072_1_1361) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_328 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1382920) ec27162_8072_1_328 ec27162_8072_1_1361

omit g in
theorem ec27162_8072_1_1604 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec27162_8072_1_328 ec27162_8072_1_1361 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec27162_8072_1_328 ec27162_8072_1_1361) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_328 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1382920) ec27162_8072_1_328 ec27162_8072_1_1361

omit g in
@[reducible] noncomputable def ec27162_8072_1_1619 :
    Nat :=
  Nat.add ec27162_8072_1_1123 ec27162_8072_1_1170

omit g in
@[reducible] noncomputable def ec27162_8072_1_1623 :
    Nat :=
  Nat.add ec27162_8072_1_1131 ec27162_8072_1_1170

omit g in
theorem ec27162_8072_1_1631 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1590 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1590 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_8072_1_1590

omit g in
theorem ec27162_8072_1_1632 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1590 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1590 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_8072_1_1590

omit g in
@[reducible] noncomputable def ec27162_8072_1_1640 :
    Nat :=
  ec27162_8072_1_3 ec27162_8072_1_1559

omit g in
@[reducible] noncomputable def ec27162_8072_1_1654 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9899)) ec27162_8072_1_1623

omit g in
theorem ec27162_8072_1_1656 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec27162_8072_1_220 ec27162_8072_1_1516 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec27162_8072_1_220 ec27162_8072_1_1516) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_220 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec27162_8072_1_220 ec27162_8072_1_1516

omit g in
theorem ec27162_8072_1_1661 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec27162_8072_1_220 ec27162_8072_1_1516 ec27162_8072_1_220 ec27162_8072_1_1516 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec27162_8072_1_220 ec27162_8072_1_1516

omit g in
@[reducible] noncomputable def ec27162_8072_1_1662 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_1619

omit g in
@[reducible] noncomputable def ec27162_8072_1_1683 :
    Nat :=
  Nat.add ec27162_8072_1_1151 ec27162_8072_1_1248

omit g in
@[reducible] noncomputable def ec27162_8072_1_1685 :
    Nat :=
  Nat.add ec27162_8072_1_1242 ec27162_8072_1_1129

omit g in
theorem ec27162_8072_1_1714 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec27162_8072_1_234 (ec27162_8072_1_1630 B) ec27162_8072_1_234 (ec27162_8072_1_1630 B) :=
  fun (B : Real) ↦ ec27162_8072_1_362 (ec27162_8072_1_1630 B)

omit g in
theorem ec27162_8072_1_1716 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec27162_8072_1_234 (ec27162_8072_1_1615 B) ec27162_8072_1_234 (ec27162_8072_1_1615 B) :=
  fun (B : Real) ↦ ec27162_8072_1_362 (ec27162_8072_1_1615 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1790 :
    Nat :=
  Nat.add ec27162_8072_1_1221 ec27162_8072_1_1294

omit g in
@[reducible] noncomputable def ec27162_8072_1_1823 :
    Nat :=
  Nat.add ec27162_8072_1_1281 ec27162_8072_1_1249

omit g in
@[reducible] noncomputable def ec27162_8072_1_1836 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_1790

omit g in
@[reducible] noncomputable def ec27162_8072_1_1841 :
    Nat :=
  Nat.add ec27162_8072_1_1239 ec27162_8072_1_1303

omit g in
theorem ec27162_8072_1_1845 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_8072_1_490 ec27162_8072_1_1667 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_8072_1_490 ec27162_8072_1_1667 d t :=
  ec27162_8072_1_648 ec27162_8072_1_1667

omit g in
theorem ec27162_8072_1_1870 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_8072_1_490 ec27162_8072_1_1667 ec27162_8072_1_490 ec27162_8072_1_1667 :=
  ec27162_8072_1_750 ec27162_8072_1_1667

omit g in
@[reducible] noncomputable def ec27162_8072_1_1878 :
    Nat :=
  Nat.add ec27162_8072_1_1254 ec27162_8072_1_1318

omit g in
@[reducible] noncomputable def ec27162_8072_1_1885 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_1823

omit g in
theorem ec27162_8072_1_1908 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27162_8072_1_316 ec27162_8072_1_1731 ec27162_8072_1_316 ec27162_8072_1_1731 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec27162_8072_1_316 ec27162_8072_1_1731

omit g in
theorem ec27162_8072_1_1910 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec27162_8072_1_325 ec27162_8072_1_1733 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec27162_8072_1_325 ec27162_8072_1_1733 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 108) ec27162_8072_1_325 ec27162_8072_1_1733

omit g in
theorem ec27162_8072_1_1915 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27162_8072_1_287 ec27162_8072_1_1728 ec27162_8072_1_287 ec27162_8072_1_1728 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec27162_8072_1_287 ec27162_8072_1_1728

omit g in
theorem ec27162_8072_1_1917 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27162_8072_1_287 ec27162_8072_1_1728 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27162_8072_1_287 ec27162_8072_1_1728 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec27162_8072_1_287 ec27162_8072_1_1728

omit g in
theorem ec27162_8072_1_1924 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec27162_8072_1_325 ec27162_8072_1_1733 ec27162_8072_1_325 ec27162_8072_1_1733 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 108) ec27162_8072_1_325 ec27162_8072_1_1733

omit g in
theorem ec27162_8072_1_1925 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27162_8072_1_316 ec27162_8072_1_1731 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27162_8072_1_316 ec27162_8072_1_1731 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec27162_8072_1_316 ec27162_8072_1_1731

omit g in
@[reducible] noncomputable def ec27162_8072_1_1940 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_1878

omit g in
theorem ec27162_8072_1_1960 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec27162_8072_1_232 ec27162_8072_1_1800 ec27162_8072_1_232 ec27162_8072_1_1800 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec27162_8072_1_232 ec27162_8072_1_1800

omit g in
theorem ec27162_8072_1_2000 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43235552526336) ec27162_8072_1_193 (ec27162_8072_1_1842 H B) ec27162_8072_1_193 (ec27162_8072_1_1842 H B) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 43235552526336) ec27162_8072_1_193 (ec27162_8072_1_1842 H B)

omit g in
theorem ec27162_8072_1_2123 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_2033 B) ec27162_8072_1_290 (ec27162_8072_1_2033 B) :=
  fun (B : Real) ↦ ec27162_8072_1_486 (ec27162_8072_1_2033 B)

omit g in
theorem ec27162_8072_1_2137 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_2033 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_2033 B) d t :=
  fun (B : Real) ↦ ec27162_8072_1_511 (ec27162_8072_1_2033 B)

omit g in
theorem ec27162_8072_1_2140 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 ec27162_8072_1_2047 ec27162_8072_1_290 ec27162_8072_1_2047 :=
  ec27162_8072_1_486 ec27162_8072_1_2047

omit g in
theorem ec27162_8072_1_2155 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 ec27162_8072_1_2047 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 ec27162_8072_1_2047 d t :=
  ec27162_8072_1_511 ec27162_8072_1_2047

omit g in
@[reducible] noncomputable def ec27162_8072_1_2158 :
    Nat :=
  Nat.add ec27162_8072_1_1328 ec27162_8072_1_1683

omit g in
@[reducible] noncomputable def ec27162_8072_1_2189 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_2158

omit g in
theorem ec27162_8072_1_2190 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3298613220) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3298613220) ec27162_8072_1_363 (ec27162_8072_1_2088 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3298613220) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3298613220) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3298613220) ec27162_8072_1_363 (ec27162_8072_1_2088 H B) d t :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3298613220) ec27162_8072_1_363 (ec27162_8072_1_2088 H B)

omit g in
theorem ec27162_8072_1_2193 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3298613220) ec27162_8072_1_363 (ec27162_8072_1_2088 H B) ec27162_8072_1_363 (ec27162_8072_1_2088 H B) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3298613220) ec27162_8072_1_363 (ec27162_8072_1_2088 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2336 :
    Nat :=
  Nat.add ec27162_8072_1_1662 ec27162_8072_1_1836

omit g in
@[reducible] noncomputable def ec27162_8072_1_2358 :
    Nat :=
  Nat.add ec27162_8072_1_2189 ec27162_8072_1_1191

omit g in
@[reducible] noncomputable def ec27162_8072_1_2369 :
    Nat :=
  Nat.add ec27162_8072_1_1685 ec27162_8072_1_1885

omit g in
theorem ec27162_8072_1_2373 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_1319 H K) ec27162_8072_1_176 (ec27162_8072_1_1119 K) :=
  fun (H K : Real) ↦ ec27162_8072_1_1547 H K ec27162_8072_1_176 (ec27162_8072_1_108 H) (ec27162_8072_1_1119 K) (ec27162_8072_1_1540 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2375 :
    Nat :=
  Nat.add ec27162_8072_1_1940 ec27162_8072_1_1654

omit g in
theorem ec27162_8072_1_2397 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14148703232) ec27162_8072_1_367 (ec27162_8072_1_2337 H B) ec27162_8072_1_367 (ec27162_8072_1_2337 H B) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 14148703232) ec27162_8072_1_367 (ec27162_8072_1_2337 H B)

omit g in
theorem ec27162_8072_1_2403 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec27162_8072_1_328 ec27162_8072_1_1361 ec27162_8072_1_225 ec27162_8072_1_1162 :=
  ec27162_8072_1_1598 ec27162_8072_1_225 ec27162_8072_1_147 ec27162_8072_1_1162 ec27162_8072_1_1586

omit g in
theorem ec27162_8072_1_2488 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec27162_8072_1_220 ec27162_8072_1_1516 ec27162_8072_1_119 ec27162_8072_1_695 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec27162_8072_1_220 ec27162_8072_1_1516 ec27162_8072_1_119 ec27162_8072_1_1179 ec27162_8072_1_695 ec27162_8072_1_1661

omit g in
theorem ec27162_8072_1_2520 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec27162_8072_1_234 (ec27162_8072_1_1615 B) ec27162_8072_1_12 (ec27162_8072_1_1474 B) :=
  fun (B : Real) ↦ ec27162_8072_1_302 (ec27162_8072_1_1615 B) ec27162_8072_1_12 B (ec27162_8072_1_1474 B) (ec27162_8072_1_1716 B)

omit g in
theorem ec27162_8072_1_2522 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec27162_8072_1_234 (ec27162_8072_1_1630 B) ec27162_8072_1_12 (ec27162_8072_1_264 B) :=
  fun (B : Real) ↦ ec27162_8072_1_302 (ec27162_8072_1_1630 B) ec27162_8072_1_12 (ec27162_8072_1_1343 B) (ec27162_8072_1_264 B) (ec27162_8072_1_1714 B)

omit g in
theorem ec27162_8072_1_2570 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_8072_1_490 ec27162_8072_1_1667 ec27162_8072_1_289 ec27162_8072_1_1364 :=
  ec27162_8072_1_1845 ec27162_8072_1_289 ec27162_8072_1_141 ec27162_8072_1_1364 ec27162_8072_1_1870

omit g in
theorem ec27162_8072_1_2583 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_1319 H K) ec27162_8072_1_16 ec27162_8072_1_606 :=
  fun (H K : Real) ↦ ec27162_8072_1_1547 H K ec27162_8072_1_16 (ec27162_8072_1_111 K) ec27162_8072_1_606 (ec27162_8072_1_2373 H K)

omit g in
theorem ec27162_8072_1_2587 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27162_8072_1_287 ec27162_8072_1_1728 ec27162_8072_1_197 ec27162_8072_1_1511 :=
  ec27162_8072_1_1917 ec27162_8072_1_197 ec27162_8072_1_147 ec27162_8072_1_1511 ec27162_8072_1_1915

omit g in
theorem ec27162_8072_1_2590 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27162_8072_1_316 ec27162_8072_1_1731 ec27162_8072_1_164 ec27162_8072_1_1512 :=
  ec27162_8072_1_1925 ec27162_8072_1_164 ec27162_8072_1_137 ec27162_8072_1_1512 ec27162_8072_1_1908

omit g in
theorem ec27162_8072_1_2591 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec27162_8072_1_325 ec27162_8072_1_1733 ec27162_8072_1_199 ec27162_8072_1_1523 :=
  ec27162_8072_1_1910 ec27162_8072_1_199 ec27162_8072_1_137 ec27162_8072_1_1523 ec27162_8072_1_1924

omit g in
theorem ec27162_8072_1_2608 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec27162_8072_1_328 ec27162_8072_1_1361 ec27162_8072_1_65 ec27162_8072_1_682 :=
  ec27162_8072_1_1598 ec27162_8072_1_65 ec27162_8072_1_141 ec27162_8072_1_682 ec27162_8072_1_2403

omit g in
theorem ec27162_8072_1_2614 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec27162_8072_1_232 ec27162_8072_1_1800 ec27162_8072_1_35 ec27162_8072_1_601 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec27162_8072_1_232 ec27162_8072_1_1800 ec27162_8072_1_35 ec27162_8072_1_1493 ec27162_8072_1_601 ec27162_8072_1_1960

omit g in
theorem ec27162_8072_1_2624 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43235552526336) ec27162_8072_1_193 (ec27162_8072_1_1842 H B) ec27162_8072_1_113 ec27162_8072_1_699 :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 43235552526336) ec27162_8072_1_193 (ec27162_8072_1_1842 H B) ec27162_8072_1_113 (ec27162_8072_1_1535 H B) ec27162_8072_1_699 (ec27162_8072_1_2000 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2663 :
    Nat :=
  Nat.add ec27162_8072_1_2336 ec27162_8072_1_2375

omit g in
@[reducible] noncomputable def ec27162_8072_1_2664 :
    Nat :=
  Nat.add ec27162_8072_1_2358 ec27162_8072_1_2369

omit g in
theorem ec27162_8072_1_2672 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_2033 B) ec27162_8072_1_176 (ec27162_8072_1_1146 B) :=
  fun (B : Real) ↦ ec27162_8072_1_2137 B ec27162_8072_1_176 ec27162_8072_1_1536 (ec27162_8072_1_1146 B) (ec27162_8072_1_2123 B)

omit g in
theorem ec27162_8072_1_2675 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 ec27162_8072_1_2047 ec27162_8072_1_176 ec27162_8072_1_1837 :=
  ec27162_8072_1_2155 ec27162_8072_1_176 ec27162_8072_1_148 ec27162_8072_1_1837 ec27162_8072_1_2140

omit g in
theorem ec27162_8072_1_2683 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3298613220) ec27162_8072_1_363 (ec27162_8072_1_2088 H B) ec27162_8072_1_165 (ec27162_8072_1_1832 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_2190 H B ec27162_8072_1_165 (ec27162_8072_1_551 H B) (ec27162_8072_1_1832 H B) (ec27162_8072_1_2193 H B)

omit g in
theorem ec27162_8072_1_2699 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_8072_1_490 ec27162_8072_1_1667 ec27162_8072_1_205 ec27162_8072_1_1163 :=
  ec27162_8072_1_1845 ec27162_8072_1_205 ec27162_8072_1_148 ec27162_8072_1_1163 ec27162_8072_1_2570

omit g in
theorem ec27162_8072_1_2714 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec27162_8072_1_287 ec27162_8072_1_1728 ec27162_8072_1_87 ec27162_8072_1_669 :=
  ec27162_8072_1_1917 ec27162_8072_1_87 ec27162_8072_1_1179 ec27162_8072_1_669 ec27162_8072_1_2587

omit g in
theorem ec27162_8072_1_2716 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec27162_8072_1_316 ec27162_8072_1_1731 ec27162_8072_1_53 ec27162_8072_1_747 :=
  ec27162_8072_1_1925 ec27162_8072_1_53 ec27162_8072_1_1179 ec27162_8072_1_747 ec27162_8072_1_2590

omit g in
theorem ec27162_8072_1_2718 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec27162_8072_1_325 ec27162_8072_1_1733 ec27162_8072_1_116 ec27162_8072_1_625 :=
  ec27162_8072_1_1910 ec27162_8072_1_116 ec27162_8072_1_1179 ec27162_8072_1_625 ec27162_8072_1_2591

omit g in
theorem ec27162_8072_1_2755 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_2033 B) ec27162_8072_1_16 ec27162_8072_1_606 :=
  fun (B : Real) ↦ ec27162_8072_1_2137 B ec27162_8072_1_16 (ec27162_8072_1_109 B) ec27162_8072_1_606 (ec27162_8072_1_2672 B)

omit g in
theorem ec27162_8072_1_2759 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_8072_1_490 ec27162_8072_1_1667 ec27162_8072_1_99 ec27162_8072_1_642 :=
  ec27162_8072_1_1845 ec27162_8072_1_99 ec27162_8072_1_137 ec27162_8072_1_642 ec27162_8072_1_2699

omit g in
theorem ec27162_8072_1_2777 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 ec27162_8072_1_2047 ec27162_8072_1_16 ec27162_8072_1_606 :=
  ec27162_8072_1_2155 ec27162_8072_1_16 ec27162_8072_1_1536 ec27162_8072_1_606 ec27162_8072_1_2675

omit g in
theorem ec27162_8072_1_2786 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3298613220) ec27162_8072_1_363 (ec27162_8072_1_2088 H B) ec27162_8072_1_91 ec27162_8072_1_615 :=
  fun (H B : Real) ↦ ec27162_8072_1_2190 H B ec27162_8072_1_91 (ec27162_8072_1_1526 H B) ec27162_8072_1_615 (ec27162_8072_1_2683 H B)

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end


