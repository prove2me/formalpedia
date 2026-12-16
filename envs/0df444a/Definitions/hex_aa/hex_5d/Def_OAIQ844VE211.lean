-- Prove2me | Definitions.hex_aa.hex_5d.Def_OAIQ844VE211
-- name    : OAIQ844VE211
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:44:04.970042+00:00
-- url     : https://prove2.me/theorems/aa5d47e9-d7ff-5ffd-b7dd-df156b8afe85
-- title:
--   Definitions bundle OAIQ844VE211 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 190 declarations of OpenAI's Lean: 142 definitions and 48 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_108`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1022`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1033`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1039`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1042`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1043`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1051`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1053`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1072`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1075`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1096`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1104`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1108`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1112`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1136`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1140`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1141`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1144`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1148`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1156`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1169`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1171`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1182`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1186`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1201`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1203`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1206`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1243`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1271`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1288`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1289`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1310`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1319`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1432`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1447`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1451`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1455`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1458`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1462` and 102 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE195`, `OAIQ844VE196` and `OAIQ844VE197` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE223` and `OAIQ844VE224`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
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
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Normed.Ring.Basic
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
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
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
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_2f.hex_ef.Def_OAIQ844VE195
import Definitions.hex_2b.hex_0d.Def_OAIQ844VE196
import Definitions.hex_75.hex_ea.Def_OAIQ844VE197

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
@[reducible] noncomputable def ec73929_3569_1_105 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → AddMonoid.{0} (@Finsupp.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_3569_1_23 B K H a))) Nat Nat.instAddMonoid

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_108 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73929_3569_1_59 B K H a) ec73929_3569_1_48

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
@[reducible] noncomputable def ec27162_7006_1_384 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_320

omit g in
@[reducible] noncomputable def ec27162_7006_1_387 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_326

omit g in
@[reducible] noncomputable def ec27162_7006_1_388 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_320

omit g in
@[reducible] noncomputable def ec27162_7006_1_397 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_326

omit g in
@[reducible] noncomputable def ec27162_7006_1_398 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_321

omit g in
@[reducible] noncomputable def ec27162_7006_1_399 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_321

omit g in
@[reducible] noncomputable def ec27162_7006_1_401 :
    Nat :=
  ec27162_7006_1_398 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_407 :
    Nat :=
  ec27162_7006_1_399 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_410 :
    Nat :=
  ec27162_7006_1_384 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_498 :
    Nat :=
  ec27162_7006_1_388 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_499 :
    Nat :=
  ec27162_7006_1_397 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_536 :
    Nat :=
  ec27162_7006_1_384 ec27162_7006_1_52

omit g in
@[reducible] noncomputable def ec27162_7006_1_545 :
    Nat :=
  Nat.mul (nat_lit 1280) ec27162_7006_1_407

omit g in
@[reducible] noncomputable def ec27162_7006_1_546 :
    Nat :=
  ec27162_7006_1_388 ec27162_7006_1_52

omit g in
@[reducible] noncomputable def ec27162_7006_1_558 :
    Nat :=
  Nat.mul (nat_lit 5957) ec27162_7006_1_499

omit g in
@[reducible] noncomputable def ec27162_7006_1_559 :
    Nat :=
  Nat.mul (nat_lit 833) ec27162_7006_1_498

omit g in
@[reducible] noncomputable def ec27162_7006_1_574 :
    Nat :=
  Nat.mul (nat_lit 7) ec27162_7006_1_498

omit g in
@[reducible] noncomputable def ec27162_7006_1_578 :
    Nat :=
  ec27162_7006_1_387 ec27162_7006_1_34

omit g in
@[reducible] noncomputable def ec27162_7006_1_579 :
    Nat :=
  ec27162_7006_1_398 ec27162_7006_1_44

omit g in
@[reducible] noncomputable def ec27162_7006_1_605 :
    Nat :=
  ec27162_7006_1_384 ec27162_7006_1_113

omit g in
@[reducible] noncomputable def ec27162_7006_1_608 :
    Nat :=
  ec27162_7006_1_399 ec27162_7006_1_130

omit g in
@[reducible] noncomputable def ec27162_7006_1_624 :
    Nat :=
  ec27162_7006_1_388 ec27162_7006_1_113

omit g in
@[reducible] noncomputable def ec27162_7006_1_632 :
    Nat :=
  Nat.mul (nat_lit 20493) ec27162_7006_1_579

omit g in
@[reducible] noncomputable def ec27162_7006_1_633 :
    Nat :=
  ec27162_7006_1_398 ec27162_7006_1_130

omit g in
@[reducible] noncomputable def ec27162_7006_1_636 :
    Nat :=
  ec27162_7006_1_397 ec27162_7006_1_133

omit g in
@[reducible] noncomputable def ec27162_7006_1_650 :
    Nat :=
  ec27162_7006_1_388 ec27162_7006_1_229

omit g in
@[reducible] noncomputable def ec27162_7006_1_651 :
    Nat :=
  ec27162_7006_1_384 ec27162_7006_1_229

omit g in
@[reducible] noncomputable def ec27162_7006_1_653 :
    Nat :=
  ec27162_7006_1_397 ec27162_7006_1_204

omit g in
@[reducible] noncomputable def ec27162_7006_1_654 :
    Nat :=
  Nat.mul (nat_lit 512) ec27162_7006_1_605

omit g in
@[reducible] noncomputable def ec27162_7006_1_666 :
    Nat :=
  ec27162_7006_1_387 ec27162_7006_1_204

omit g in
@[reducible] noncomputable def ec27162_7006_1_679 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_7006_1_633

omit g in
@[reducible] noncomputable def ec27162_7006_1_680 :
    Nat :=
  ec27162_7006_1_399 ec27162_7006_1_249

omit g in
@[reducible] noncomputable def ec27162_7006_1_691 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_7006_1_651

omit g in
@[reducible] noncomputable def ec27162_7006_1_705 :
    Nat :=
  Nat.mul (nat_lit 1) ec27162_7006_1_650

omit g in
@[reducible] noncomputable def ec27162_7006_1_718 :
    Nat :=
  Nat.mul (nat_lit 2560) ec27162_7006_1_653

omit g in
@[reducible] noncomputable def ec27162_7006_1_853 :
    Nat :=
  Nat.add ec27162_7006_1_632 ec27162_7006_1_545

omit g in
@[reducible] noncomputable def ec27162_7006_1_858 :
    Nat :=
  Nat.add ec27162_7006_1_679 ec27162_7006_1_401

omit g in
@[reducible] noncomputable def ec27162_7006_1_878 :
    Nat :=
  Nat.add ec27162_7006_1_654 ec27162_7006_1_559

omit g in
@[reducible] noncomputable def ec27162_7006_1_893 :
    Nat :=
  Nat.add ec27162_7006_1_578 ec27162_7006_1_666

omit g in
@[reducible] noncomputable def ec27162_7006_1_898 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_890

omit g in
@[reducible] noncomputable def ec27162_7006_1_901 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_890

omit g in
@[reducible] noncomputable def ec27162_7006_1_908 :
    Nat :=
  ec27162_7006_1_9 ec27162_7006_1_853

omit g in
@[reducible] noncomputable def ec27162_7006_1_912 :
    Nat :=
  Nat.add ec27162_7006_1_691 ec27162_7006_1_574

omit g in
@[reducible] noncomputable def ec27162_7006_1_920 :
    Nat :=
  Nat.add ec27162_7006_1_558 ec27162_7006_1_718

omit g in
@[reducible] noncomputable def ec27162_7006_1_924 :
    Nat :=
  ec27162_7006_1_901 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_926 :
    Nat :=
  ec27162_7006_1_898 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_927 :
    Nat :=
  ec27162_7006_1_16 ec27162_7006_1_878

omit g in
@[reducible] noncomputable def ec27162_7006_1_933 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_7006_1_924

omit g in
@[reducible] noncomputable def ec27162_7006_1_936 :
    Nat :=
  ec27162_7006_1_901 ec27162_7006_1_21

omit g in
@[reducible] noncomputable def ec27162_7006_1_938 :
    Nat :=
  ec27162_7006_1_898 ec27162_7006_1_21

omit g in
@[reducible] noncomputable def ec27162_7006_1_942 :
    Nat :=
  Nat.mul (nat_lit 69) ec27162_7006_1_926

omit g in
@[reducible] noncomputable def ec27162_7006_1_944 :
    Nat :=
  Nat.add ec27162_7006_1_705 ec27162_7006_1_624

omit g in
@[reducible] noncomputable def ec27162_7006_1_950 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 511)) ec27162_7006_1_912

omit g in
@[reducible] noncomputable def ec27162_7006_1_953 :
    Nat :=
  ec27162_7006_1_30 ec27162_7006_1_920

omit g in
@[reducible] noncomputable def ec27162_7006_1_959 :
    Nat :=
  ec27162_7006_1_901 ec27162_7006_1_129

omit g in
@[reducible] noncomputable def ec27162_7006_1_973 :
    Nat :=
  ec27162_7006_1_898 ec27162_7006_1_129

omit g in
@[reducible] noncomputable def ec27162_7006_1_977 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24908)) ec27162_7006_1_933

omit g in
@[reducible] noncomputable def ec27162_7006_1_983 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_7006_1_973

omit g in
@[reducible] noncomputable def ec27162_7006_1_985 :
    Nat :=
  ec27162_7006_1_898 ec27162_7006_1_222

omit g in
@[reducible] noncomputable def ec27162_7006_1_987 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_7006_1_959

omit g in
@[reducible] noncomputable def ec27162_7006_1_991 :
    Nat :=
  ec27162_7006_1_901 ec27162_7006_1_222

omit g in
theorem ec27162_7006_1_1007 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44308) ec27162_7006_1_226 ec27162_7006_1_892 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44308) ec27162_7006_1_226 ec27162_7006_1_892) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_226 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44308) ec27162_7006_1_226 ec27162_7006_1_892

omit g in
theorem ec27162_7006_1_1014 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44308) ec27162_7006_1_226 ec27162_7006_1_892 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44308) ec27162_7006_1_226 ec27162_7006_1_892) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_226 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44308) ec27162_7006_1_226 ec27162_7006_1_892

omit g in
theorem ec27162_7006_1_1018 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44308) ec27162_7006_1_226 ec27162_7006_1_892 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44308) ec27162_7006_1_226 ec27162_7006_1_892 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44308) ec27162_7006_1_226 ec27162_7006_1_892

omit g in
@[reducible] noncomputable def ec27162_7006_1_1022 :
    Nat :=
  Nat.mul (nat_lit 594) ec27162_7006_1_985

omit g in
@[reducible] noncomputable def ec27162_7006_1_1033 :
    Nat :=
  ec27162_7006_1_898 ec27162_7006_1_334

omit g in
@[reducible] noncomputable def ec27162_7006_1_1039 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_7006_1_991

omit g in
theorem ec27162_7006_1_1040 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1015 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1015 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_7006_1_1015

omit g in
@[reducible] noncomputable def ec27162_7006_1_1042 :
    Nat :=
  Nat.mul (nat_lit 1) ec27162_7006_1_991

omit g in
@[reducible] noncomputable def ec27162_7006_1_1043 :
    Nat :=
  ec27162_7006_1_901 ec27162_7006_1_334

omit g in
@[reducible] noncomputable def ec27162_7006_1_1051 :
    Nat :=
  ec27162_7006_1_898 ec27162_7006_1_476

omit g in
@[reducible] noncomputable def ec27162_7006_1_1053 :
    Nat :=
  ec27162_7006_1_901 ec27162_7006_1_476

omit g in
theorem ec27162_7006_1_1063 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec27162_7006_1_138 ec27162_7006_1_972 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec27162_7006_1_138 ec27162_7006_1_972) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_138 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec27162_7006_1_138 ec27162_7006_1_972

omit g in
theorem ec27162_7006_1_1064 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec27162_7006_1_138 ec27162_7006_1_972 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec27162_7006_1_138 ec27162_7006_1_972) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_138 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec27162_7006_1_138 ec27162_7006_1_972

omit g in
theorem ec27162_7006_1_1068 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec27162_7006_1_138 ec27162_7006_1_972 ec27162_7006_1_138 ec27162_7006_1_972 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec27162_7006_1_138 ec27162_7006_1_972

omit g in
@[reducible] noncomputable def ec27162_7006_1_1072 :
    Nat :=
  ec27162_7006_1_901 ec27162_7006_1_563

omit g in
@[reducible] noncomputable def ec27162_7006_1_1075 :
    Nat :=
  ec27162_7006_1_898 ec27162_7006_1_563

omit g in
theorem ec27162_7006_1_1082 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1067 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1067 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_7006_1_1067

omit g in
theorem ec27162_7006_1_1086 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1067 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1067 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_7006_1_1067

omit g in
@[reducible] noncomputable def ec27162_7006_1_1096 :
    Nat :=
  ec27162_7006_1_898 ec27162_7006_1_604

omit g in
@[reducible] noncomputable def ec27162_7006_1_1104 :
    Nat :=
  Nat.add ec27162_7006_1_893 ec27162_7006_1_636

omit g in
@[reducible] noncomputable def ec27162_7006_1_1108 :
    Nat :=
  ec27162_7006_1_901 ec27162_7006_1_604

omit g in
@[reducible] noncomputable def ec27162_7006_1_1112 :
    Nat :=
  Nat.add ec27162_7006_1_858 ec27162_7006_1_680

omit g in
@[reducible] noncomputable def ec27162_7006_1_1136 :
    Nat :=
  ec27162_7006_1_901 ec27162_7006_1_681

omit g in
@[reducible] noncomputable def ec27162_7006_1_1140 :
    Nat :=
  ec27162_7006_1_898 ec27162_7006_1_681

omit g in
@[reducible] noncomputable def ec27162_7006_1_1141 :
    Nat :=
  Nat.add ec27162_7006_1_536 ec27162_7006_1_944

omit g in
@[reducible] noncomputable def ec27162_7006_1_1144 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 655359)) ec27162_7006_1_1104

omit g in
@[reducible] noncomputable def ec27162_7006_1_1148 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec27162_7006_1_1112

omit g in
@[reducible] noncomputable def ec27162_7006_1_1156 :
    Nat :=
  ec27162_7006_1_901 ec27162_7006_1_709

omit g in
@[reducible] noncomputable def ec27162_7006_1_1169 :
    Nat :=
  ec27162_7006_1_898 ec27162_7006_1_709

omit g in
@[reducible] noncomputable def ec27162_7006_1_1171 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5119)) ec27162_7006_1_1141

omit g in
@[reducible] noncomputable def ec27162_7006_1_1182 :
    Nat :=
  ec27162_7006_1_898 ec27162_7006_1_733

omit g in
@[reducible] noncomputable def ec27162_7006_1_1186 :
    Nat :=
  ec27162_7006_1_901 ec27162_7006_1_733

omit g in
theorem ec27162_7006_1_1196 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec27162_7006_1_320 ec27162_7006_1_1065 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109096) ec27162_7006_1_320 ec27162_7006_1_1065) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_320 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 109096) ec27162_7006_1_320 ec27162_7006_1_1065

omit g in
theorem ec27162_7006_1_1197 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_7006_1_321 ec27162_7006_1_1069 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec27162_7006_1_321 ec27162_7006_1_1069) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_321 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17874000) ec27162_7006_1_321 ec27162_7006_1_1069

omit g in
theorem ec27162_7006_1_1198 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_7006_1_321 ec27162_7006_1_1069 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_7006_1_321 ec27162_7006_1_1069 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17874000) ec27162_7006_1_321 ec27162_7006_1_1069

omit g in
@[reducible] noncomputable def ec27162_7006_1_1201 :
    Nat :=
  ec27162_7006_1_901 ec27162_7006_1_777

omit g in
@[reducible] noncomputable def ec27162_7006_1_1203 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_7006_1_1182

omit g in
@[reducible] noncomputable def ec27162_7006_1_1206 :
    Nat :=
  ec27162_7006_1_898 ec27162_7006_1_777

omit g in
theorem ec27162_7006_1_1207 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec27162_7006_1_320 ec27162_7006_1_1065 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109096) ec27162_7006_1_320 ec27162_7006_1_1065) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_320 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 109096) ec27162_7006_1_320 ec27162_7006_1_1065

omit g in
theorem ec27162_7006_1_1210 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec27162_7006_1_320 ec27162_7006_1_1065 ec27162_7006_1_320 ec27162_7006_1_1065 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 109096) ec27162_7006_1_320 ec27162_7006_1_1065

omit g in
theorem ec27162_7006_1_1213 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec27162_7006_1_320 ec27162_7006_1_1065 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec27162_7006_1_320 ec27162_7006_1_1065 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 109096) ec27162_7006_1_320 ec27162_7006_1_1065

omit g in
theorem ec27162_7006_1_1217 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_7006_1_321 ec27162_7006_1_1069 ec27162_7006_1_321 ec27162_7006_1_1069 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17874000) ec27162_7006_1_321 ec27162_7006_1_1069

omit g in
theorem ec27162_7006_1_1219 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_7006_1_321 ec27162_7006_1_1069 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec27162_7006_1_321 ec27162_7006_1_1069) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_321 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17874000) ec27162_7006_1_321 ec27162_7006_1_1069

omit g in
theorem ec27162_7006_1_1223 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1214 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1214 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1214 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_7006_1_1214

omit g in
theorem ec27162_7006_1_1224 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1214 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1214 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1214 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_7006_1_1214

omit g in
theorem ec27162_7006_1_1228 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1199 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1199 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_7006_1_1199

omit g in
theorem ec27162_7006_1_1229 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1199 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1199 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_7006_1_1199

omit g in
theorem ec27162_7006_1_1230 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1214 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1214 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_7006_1_1214

omit g in
theorem ec27162_7006_1_1233 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1214 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_7006_1_1214 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_7006_1_1214

omit g in
theorem ec27162_7006_1_1234 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1214 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1214 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_7006_1_1214

omit g in
theorem ec27162_7006_1_1236 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec27162_7006_1_246 ec27162_7006_1_1126 ec27162_7006_1_246 ec27162_7006_1_1126 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 50700) ec27162_7006_1_246 ec27162_7006_1_1126

omit g in
theorem ec27162_7006_1_1240 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec27162_7006_1_193 ec27162_7006_1_1123 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec27162_7006_1_193 ec27162_7006_1_1123) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_193 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 108) ec27162_7006_1_193 ec27162_7006_1_1123

omit g in
@[reducible] noncomputable def ec27162_7006_1_1243 :
    Nat :=
  ec27162_7006_1_898 ec27162_7006_1_805

omit g in
theorem ec27162_7006_1_1244 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec27162_7006_1_193 ec27162_7006_1_1123 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec27162_7006_1_193 ec27162_7006_1_1123 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 108) ec27162_7006_1_193 ec27162_7006_1_1123

omit g in
theorem ec27162_7006_1_1246 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec27162_7006_1_193 ec27162_7006_1_1123 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec27162_7006_1_193 ec27162_7006_1_1123) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_193 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 108) ec27162_7006_1_193 ec27162_7006_1_1123

omit g in
theorem ec27162_7006_1_1254 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec27162_7006_1_246 ec27162_7006_1_1126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec27162_7006_1_246 ec27162_7006_1_1126 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 50700) ec27162_7006_1_246 ec27162_7006_1_1126

omit g in
theorem ec27162_7006_1_1257 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec27162_7006_1_193 ec27162_7006_1_1123 ec27162_7006_1_193 ec27162_7006_1_1123 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 108) ec27162_7006_1_193 ec27162_7006_1_1123

omit g in
@[reducible] noncomputable def ec27162_7006_1_1271 :
    Nat :=
  ec27162_7006_1_901 ec27162_7006_1_805

omit g in
theorem ec27162_7006_1_1275 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1247 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1247 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_7006_1_1247

omit g in
theorem ec27162_7006_1_1283 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1247 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1247 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_7006_1_1247

omit g in
@[reducible] noncomputable def ec27162_7006_1_1288 :
    Nat :=
  ec27162_7006_1_898 ec27162_7006_1_827

omit g in
@[reducible] noncomputable def ec27162_7006_1_1289 :
    Nat :=
  ec27162_7006_1_901 ec27162_7006_1_827

omit g in
theorem ec27162_7006_1_1302 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec27162_7006_1_323 (ec27162_7006_1_1134 B K) ec27162_7006_1_323 (ec27162_7006_1_1134 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_461 (ec27162_7006_1_1134 B K)

omit g in
theorem ec27162_7006_1_1307 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec27162_7006_1_323 (ec27162_7006_1_1134 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26532) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec27162_7006_1_323 (ec27162_7006_1_1134 B K) d t :=
  fun (B K : Real) ↦ ec27162_7006_1_488 (ec27162_7006_1_1134 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1310 :
    Nat :=
  ec27162_7006_1_901 ec27162_7006_1_867

omit g in
@[reducible] noncomputable def ec27162_7006_1_1319 :
    Nat :=
  ec27162_7006_1_898 ec27162_7006_1_867

omit g in
theorem ec27162_7006_1_1364 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6007316) ec27162_7006_1_125 (ec27162_7006_1_1324 B K) ec27162_7006_1_125 (ec27162_7006_1_1324 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6007316) ec27162_7006_1_125 (ec27162_7006_1_1324 B K)

omit g in
theorem ec27162_7006_1_1386 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1214 ec27162_7006_1_157 ec27162_7006_1_498 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_7006_1_1214 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_7006_1_157) (Nat.mul n ec27162_7006_1_498) :=
  ec27162_7006_1_1234 ec27162_7006_1_157 ec27162_7006_1_498

omit g in
@[reducible] noncomputable def ec27162_7006_1_1432 :
    Nat :=
  Nat.add ec27162_7006_1_942 ec27162_7006_1_1039

omit g in
@[reducible] noncomputable def ec27162_7006_1_1447 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 360)) ec27162_7006_1_1432

omit g in
@[reducible] noncomputable def ec27162_7006_1_1451 :
    Nat :=
  Nat.add ec27162_7006_1_1022 ec27162_7006_1_987

omit g in
@[reducible] noncomputable def ec27162_7006_1_1455 :
    Nat :=
  Nat.add ec27162_7006_1_983 ec27162_7006_1_1043

omit g in
@[reducible] noncomputable def ec27162_7006_1_1458 :
    Nat :=
  Nat.add ec27162_7006_1_908 ec27162_7006_1_1148

omit g in
@[reducible] noncomputable def ec27162_7006_1_1462 :
    Nat :=
  ec27162_7006_1_70 ec27162_7006_1_1455

omit g in
@[reducible] noncomputable def ec27162_7006_1_1463 :
    Nat :=
  ec27162_7006_1_69 ec27162_7006_1_1451

omit g in
@[reducible] noncomputable def ec27162_7006_1_1470 :
    Nat :=
  Nat.add ec27162_7006_1_953 ec27162_7006_1_1144

omit g in
@[reducible] noncomputable def ec27162_7006_1_1471 :
    Nat :=
  Nat.add ec27162_7006_1_927 ec27162_7006_1_1171

omit g in
@[reducible] noncomputable def ec27162_7006_1_1475 :
    Nat :=
  Nat.add ec27162_7006_1_1051 ec27162_7006_1_1072

omit g in
@[reducible] noncomputable def ec27162_7006_1_1484 :
    Nat :=
  ec27162_7006_1_70 ec27162_7006_1_1475

omit g in
@[reducible] noncomputable def ec27162_7006_1_1486 :
    Nat :=
  Nat.add ec27162_7006_1_985 ec27162_7006_1_1186

omit g in
@[reducible] noncomputable def ec27162_7006_1_1490 :
    Nat :=
  Nat.add ec27162_7006_1_1288 ec27162_7006_1_938

omit g in
@[reducible] noncomputable def ec27162_7006_1_1494 :
    Nat :=
  ec27162_7006_1_45 ec27162_7006_1_1486

omit g in
@[reducible] noncomputable def ec27162_7006_1_1502 :
    Nat :=
  Nat.add ec27162_7006_1_1201 ec27162_7006_1_1042

omit g in
@[reducible] noncomputable def ec27162_7006_1_1503 :
    Nat :=
  Nat.add ec27162_7006_1_1203 ec27162_7006_1_1033

omit g in
@[reducible] noncomputable def ec27162_7006_1_1506 :
    Nat :=
  ec27162_7006_1_70 ec27162_7006_1_1490

omit g in
@[reducible] noncomputable def ec27162_7006_1_1531 :
    Nat :=
  Nat.add ec27162_7006_1_1136 ec27162_7006_1_1156

omit g in
@[reducible] noncomputable def ec27162_7006_1_1543 :
    Nat :=
  Nat.add ec27162_7006_1_1053 ec27162_7006_1_1289

omit g in
@[reducible] noncomputable def ec27162_7006_1_1554 :
    Nat :=
  Nat.add ec27162_7006_1_1243 ec27162_7006_1_1108

omit g in
@[reducible] noncomputable def ec27162_7006_1_1568 :
    Nat :=
  ec27162_7006_1_70 ec27162_7006_1_1554

omit g in
theorem ec27162_7006_1_1578 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44308) ec27162_7006_1_226 ec27162_7006_1_892 ec27162_7006_1_110 ec27162_7006_1_725 :=
  ec27162_7006_1_1018 ec27162_7006_1_110 ec27162_7006_1_85 ec27162_7006_1_725 ec27162_7006_1_1013

omit g in
@[reducible] noncomputable def ec27162_7006_1_1599 :
    Nat :=
  Nat.add ec27162_7006_1_1169 ec27162_7006_1_1319

omit g in
@[reducible] noncomputable def ec27162_7006_1_1609 :
    Nat :=
  ec27162_7006_1_70 ec27162_7006_1_1599

omit g in
@[reducible] noncomputable def ec27162_7006_1_1622 :
    Nat :=
  Nat.add ec27162_7006_1_977 ec27162_7006_1_1447

omit g in
@[reducible] noncomputable def ec27162_7006_1_1623 :
    Nat :=
  Nat.add ec27162_7006_1_1271 ec27162_7006_1_1310

omit g in
theorem ec27162_7006_1_1633 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec27162_7006_1_138 ec27162_7006_1_972 ec27162_7006_1_71 ec27162_7006_1_469 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec27162_7006_1_138 ec27162_7006_1_972 ec27162_7006_1_71 ec27162_7006_1_740 ec27162_7006_1_469 ec27162_7006_1_1068

omit g in
@[reducible] noncomputable def ec27162_7006_1_1674 :
    Nat :=
  Nat.add ec27162_7006_1_1503 ec27162_7006_1_936

omit g in
@[reducible] noncomputable def ec27162_7006_1_1680 :
    Nat :=
  ec27162_7006_1_70 ec27162_7006_1_1674

omit g in
@[reducible] noncomputable def ec27162_7006_1_1702 :
    Nat :=
  Nat.add ec27162_7006_1_1140 ec27162_7006_1_1502

omit g in
@[reducible] noncomputable def ec27162_7006_1_1703 :
    Nat :=
  Nat.add ec27162_7006_1_1075 ec27162_7006_1_1531

omit g in
@[reducible] noncomputable def ec27162_7006_1_1714 :
    Nat :=
  ec27162_7006_1_70 ec27162_7006_1_1703

omit g in
@[reducible] noncomputable def ec27162_7006_1_1716 :
    Nat :=
  ec27162_7006_1_70 ec27162_7006_1_1702

omit g in
@[reducible] noncomputable def ec27162_7006_1_1717 :
    Nat :=
  Nat.add ec27162_7006_1_1096 ec27162_7006_1_1543

omit g in
theorem ec27162_7006_1_1718 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec27162_7006_1_320 ec27162_7006_1_1065 ec27162_7006_1_229 ec27162_7006_1_891 :=
  ec27162_7006_1_1213 ec27162_7006_1_229 ec27162_7006_1_89 ec27162_7006_1_891 ec27162_7006_1_1210

omit g in
@[reducible] noncomputable def ec27162_7006_1_1721 :
    Nat :=
  ec27162_7006_1_70 ec27162_7006_1_1717

omit g in
theorem ec27162_7006_1_1729 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec27162_7006_1_246 ec27162_7006_1_1126 ec27162_7006_1_112 ec27162_7006_1_722 :=
  ec27162_7006_1_1254 ec27162_7006_1_112 ec27162_7006_1_740 ec27162_7006_1_722 ec27162_7006_1_1236

omit g in
theorem ec27162_7006_1_1731 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec27162_7006_1_193 ec27162_7006_1_1123 ec27162_7006_1_105 ec27162_7006_1_963 :=
  ec27162_7006_1_1244 ec27162_7006_1_105 ec27162_7006_1_89 ec27162_7006_1_963 ec27162_7006_1_1257

omit g in
theorem ec27162_7006_1_1736 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44308) ec27162_7006_1_226 ec27162_7006_1_892 ec27162_7006_1_10 ec27162_7006_1_467 :=
  ec27162_7006_1_1018 ec27162_7006_1_10 ec27162_7006_1_86 ec27162_7006_1_467 ec27162_7006_1_1578

omit g in
theorem ec27162_7006_1_1738 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec27162_7006_1_323 (ec27162_7006_1_1134 B K) ec27162_7006_1_194 (ec27162_7006_1_966 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_1307 B K ec27162_7006_1_194 (ec27162_7006_1_47 K) (ec27162_7006_1_966 B K) (ec27162_7006_1_1302 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1751 :
    Nat :=
  Nat.add ec27162_7006_1_1206 ec27162_7006_1_1623

omit g in
@[reducible] noncomputable def ec27162_7006_1_1766 :
    Nat :=
  ec27162_7006_1_70 ec27162_7006_1_1751

omit g in
theorem ec27162_7006_1_1792 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6007316) ec27162_7006_1_125 (ec27162_7006_1_1324 B K) ec27162_7006_1_13 ec27162_7006_1_403 :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6007316) ec27162_7006_1_125 (ec27162_7006_1_1324 B K) ec27162_7006_1_13 (ec27162_7006_1_1093 B K) ec27162_7006_1_403 (ec27162_7006_1_1364 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1807 :
    Nat :=
  Nat.add ec27162_7006_1_1463 ec27162_7006_1_1622

omit g in
@[reducible] noncomputable def ec27162_7006_1_1818 :
    Nat :=
  Nat.add ec27162_7006_1_1609 ec27162_7006_1_1494

omit g in
@[reducible] noncomputable def ec27162_7006_1_1839 :
    Nat :=
  Nat.add ec27162_7006_1_1506 ec27162_7006_1_1680

omit g in
theorem ec27162_7006_1_1842 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec27162_7006_1_246 ec27162_7006_1_1126 ec27162_7006_1_42 ec27162_7006_1_447 :=
  ec27162_7006_1_1254 ec27162_7006_1_42 ec27162_7006_1_97 ec27162_7006_1_447 ec27162_7006_1_1729

omit g in
theorem ec27162_7006_1_1844 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec27162_7006_1_320 ec27162_7006_1_1065 ec27162_7006_1_113 ec27162_7006_1_724 :=
  ec27162_7006_1_1213 ec27162_7006_1_113 ec27162_7006_1_97 ec27162_7006_1_724 ec27162_7006_1_1718

omit g in
@[reducible] noncomputable def ec27162_7006_1_1853 :
    Nat :=
  Nat.add ec27162_7006_1_1484 ec27162_7006_1_1721

omit g in
theorem ec27162_7006_1_1866 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec27162_7006_1_193 ec27162_7006_1_1123 ec27162_7006_1_62 ec27162_7006_1_441 :=
  ec27162_7006_1_1244 ec27162_7006_1_62 ec27162_7006_1_740 ec27162_7006_1_441 ec27162_7006_1_1731

omit g in
@[reducible] noncomputable def ec27162_7006_1_1871 :
    Nat :=
  Nat.add ec27162_7006_1_1716 ec27162_7006_1_1568

omit g in
theorem ec27162_7006_1_1903 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec27162_7006_1_320 ec27162_7006_1_1065 ec27162_7006_1_52 ec27162_7006_1_421 :=
  ec27162_7006_1_1213 ec27162_7006_1_52 ec27162_7006_1_86 ec27162_7006_1_421 ec27162_7006_1_1844

omit g in
@[reducible] noncomputable def ec27162_7006_1_1915 :
    Nat :=
  Nat.add ec27162_7006_1_1714 ec27162_7006_1_1766

omit g in
@[reducible] noncomputable def ec27162_7006_1_1917 :
    Nat :=
  Nat.add ec27162_7006_1_1462 ec27162_7006_1_1853

omit g in
@[reducible] noncomputable def ec27162_7006_1_1949 :
    Nat :=
  Nat.add ec27162_7006_1_1818 ec27162_7006_1_1839

omit g in
@[reducible] noncomputable def ec27162_7006_1_1992 :
    Nat :=
  Nat.add ec27162_7006_1_1915 ec27162_7006_1_1871

omit g in
@[reducible] noncomputable def ec27162_7006_1_2042 :
    Nat :=
  Nat.add ec27162_7006_1_1807 ec27162_7006_1_1949

omit g in
@[reducible] noncomputable def ec27162_7006_1_2081 :
    Nat :=
  Nat.add ec27162_7006_1_1917 ec27162_7006_1_1992

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quantitative bounds for simultaneous transport

A cost `d` bounds the leakage and, after multiplication by the rate
at the given label, the logarithm of each absolute row sum. These
bounds add under composition.

The hierarchy bounds `S^300` by `X`, `exp (10000 * X)` by `H`, and
`H²` by `log q`. We use `span P a` for `exp (-a * X) * H`. In particular
`span P 388` bounds the log size of the helper values.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

variable (P : ProbeParameters)

@[reducible] noncomputable def ec74239_1292_1_194 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614078674587999085190971392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614078674587999085190971392) ec74239_1292_1_63) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614078674587999085190971392) ec74239_1292_1_63 (ec74239_1292_1_11 P) (ec74239_1292_1_174 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


