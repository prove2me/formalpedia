-- Prove2me | Definitions.hex_bb.hex_14.Def_OAIQ844VE446
-- name    : OAIQ844VE446
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T00:04:36.468036+00:00
-- url     : https://prove2.me/theorems/bb1489f5-9839-556e-87ac-d9b8f588563e
-- title:
--   Definitions bundle OAIQ844VE446 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 203 declarations of OpenAI's Lean: 165 definitions and 38 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_101`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1017`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_112`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_115`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_118`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_121`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_139`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_142`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_144`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_148`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_160`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_164`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_167`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_169`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_171`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_172`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_173`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_174`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_175`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_179`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_183`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_184`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_187`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_200`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_206`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_209`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_213`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_214`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_221`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_230`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_233`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_244`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_248`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_253`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_254`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_256`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_257`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_260`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_263` and 125 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE439`, `OAIQ844VE440`, `OAIQ844VE441` and `OAIQ844VE442` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE450`, `OAIQ844VE452`, `OAIQ844VE453`, `OAIQ844VE454` and `OAIQ844VE458`.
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
import Definitions.hex_25.hex_01.Def_OAIQ844VE439
import Definitions.hex_70.hex_ce.Def_OAIQ844VE440
import Definitions.hex_d5.hex_fd.Def_OAIQ844VE441
import Definitions.hex_33.hex_a9.Def_OAIQ844VE442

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

/-! ## Single correction -/

/-! ## Correcting -/

omit g [Fact p.Prime] in
theorem ec73929_6895_1_1777 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {a₁ a₂ : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)} (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p) → Prop), @Eq.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (ec73929_6895_1_35 p)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_6895_1_1705 B K H a p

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

/-! ## Lift -/

omit g in
@[reducible] noncomputable def ec27162_10641_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec27162_10641_1_5

omit g in
@[reducible] noncomputable def ec27162_10641_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec27162_10641_1_4

omit g in
@[reducible] noncomputable def ec27162_10641_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec27162_10641_1_30

omit g in
@[reducible] noncomputable def ec27162_10641_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec27162_10641_1_8

omit g in
@[reducible] noncomputable def ec27162_10641_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_66

omit g in
@[reducible] noncomputable def ec27162_10641_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_61

omit g in
@[reducible] noncomputable def ec27162_10641_1_90 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_61

omit g in
@[reducible] noncomputable def ec27162_10641_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_66

omit g in
@[reducible] noncomputable def ec27162_10641_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec27162_10641_1_74

omit g in
@[reducible] noncomputable def ec27162_10641_1_101 :
    Nat :=
  ec27162_10641_1_90 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec27162_10641_1_72

omit g in
@[reducible] noncomputable def ec27162_10641_1_112 :
    Nat :=
  ec27162_10641_1_94 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_115 :
    Nat :=
  ec27162_10641_1_87 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec27162_10641_1_63

omit g in
@[reducible] noncomputable def ec27162_10641_1_121 :
    Nat :=
  ec27162_10641_1_82 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_139 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_108

omit g in
@[reducible] noncomputable def ec27162_10641_1_142 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_108

omit g in
@[reducible] noncomputable def ec27162_10641_1_144 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec27162_10641_1_115

omit g in
@[reducible] noncomputable def ec27162_10641_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec27162_10641_1_97

omit g in
@[reducible] noncomputable def ec27162_10641_1_160 :
    Nat :=
  Nat.mul (nat_lit 70) ec27162_10641_1_121

omit g in
@[reducible] noncomputable def ec27162_10641_1_164 :
    Nat :=
  ec27162_10641_1_94 ec27162_10641_1_30

omit g in
@[reducible] noncomputable def ec27162_10641_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80000000012) ec27162_10641_1_108

omit g in
@[reducible] noncomputable def ec27162_10641_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800000002640) ec27162_10641_1_114

omit g in
@[reducible] noncomputable def ec27162_10641_1_171 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_10641_1_101

omit g in
@[reducible] noncomputable def ec27162_10641_1_172 :
    Nat :=
  ec27162_10641_1_90 ec27162_10641_1_4

omit g in
@[reducible] noncomputable def ec27162_10641_1_173 :
    Nat :=
  ec27162_10641_1_82 ec27162_10641_1_30

omit g in
@[reducible] noncomputable def ec27162_10641_1_174 :
    Nat :=
  ec27162_10641_1_142 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_175 :
    Nat :=
  ec27162_10641_1_139 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_179 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_169

omit g in
@[reducible] noncomputable def ec27162_10641_1_183 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_167

omit g in
@[reducible] noncomputable def ec27162_10641_1_184 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_167

omit g in
@[reducible] noncomputable def ec27162_10641_1_187 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_169

omit g in
@[reducible] noncomputable def ec27162_10641_1_200 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec27162_10641_1_175

omit g in
@[reducible] noncomputable def ec27162_10641_1_206 :
    Nat :=
  ec27162_10641_1_183 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_209 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_10641_1_164

omit g in
@[reducible] noncomputable def ec27162_10641_1_213 :
    Nat :=
  ec27162_10641_1_184 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_214 :
    Nat :=
  ec27162_10641_1_179 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_221 :
    Nat :=
  ec27162_10641_1_187 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_230 :
    Nat :=
  ec27162_10641_1_142 ec27162_10641_1_24

omit g in
@[reducible] noncomputable def ec27162_10641_1_233 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec27162_10641_1_171

omit g in
@[reducible] noncomputable def ec27162_10641_1_244 :
    Nat :=
  ec27162_10641_1_179 ec27162_10641_1_31

omit g in
@[reducible] noncomputable def ec27162_10641_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) ec27162_10641_1_194

omit g in
@[reducible] noncomputable def ec27162_10641_1_253 :
    Nat :=
  Nat.mul (nat_lit 7) ec27162_10641_1_221

omit g in
@[reducible] noncomputable def ec27162_10641_1_254 :
    Nat :=
  ec27162_10641_1_139 ec27162_10641_1_75

omit g in
@[reducible] noncomputable def ec27162_10641_1_256 :
    Nat :=
  Nat.mul (nat_lit 20000000000) ec27162_10641_1_214

omit g in
@[reducible] noncomputable def ec27162_10641_1_257 :
    Nat :=
  Nat.mul (nat_lit 20000000000) ec27162_10641_1_213

omit g in
@[reducible] noncomputable def ec27162_10641_1_260 :
    Nat :=
  ec27162_10641_1_142 ec27162_10641_1_75

omit g in
@[reducible] noncomputable def ec27162_10641_1_263 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_10641_1_221

omit g in
@[reducible] noncomputable def ec27162_10641_1_264 :
    Nat :=
  ec27162_10641_1_183 ec27162_10641_1_24

omit g in
@[reducible] noncomputable def ec27162_10641_1_281 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_10641_1_254

omit g in
@[reducible] noncomputable def ec27162_10641_1_282 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910326400) ec27162_10641_1_247

omit g in
@[reducible] noncomputable def ec27162_10641_1_284 :
    Nat :=
  Nat.add ec27162_10641_1_244 (nat_lit 0)

omit g in
@[reducible] noncomputable def ec27162_10641_1_285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) ec27162_10641_1_261

omit g in
@[reducible] noncomputable def ec27162_10641_1_289 :
    Nat :=
  ec27162_10641_1_183 ec27162_10641_1_75

omit g in
@[reducible] noncomputable def ec27162_10641_1_295 :
    Nat :=
  ec27162_10641_1_184 ec27162_10641_1_75

omit g in
@[reducible] noncomputable def ec27162_10641_1_296 :
    Nat :=
  ec27162_10641_1_179 ec27162_10641_1_58

omit g in
@[reducible] noncomputable def ec27162_10641_1_297 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) ec27162_10641_1_248

omit g in
@[reducible] noncomputable def ec27162_10641_1_300 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 199999999551)) ec27162_10641_1_263

omit g in
@[reducible] noncomputable def ec27162_10641_1_306 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_10641_1_296

omit g in
@[reducible] noncomputable def ec27162_10641_1_308 :
    Nat :=
  ec27162_10641_1_187 ec27162_10641_1_114

omit g in
@[reducible] noncomputable def ec27162_10641_1_311 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) ec27162_10641_1_283

omit g in
@[reducible] noncomputable def ec27162_10641_1_313 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) ec27162_10641_1_285

omit g in
@[reducible] noncomputable def ec27162_10641_1_315 :
    Nat :=
  ec27162_10641_1_183 ec27162_10641_1_108

omit g in
@[reducible] noncomputable def ec27162_10641_1_319 :
    Nat :=
  ec27162_10641_1_184 ec27162_10641_1_108

omit g in
@[reducible] noncomputable def ec27162_10641_1_321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) ec27162_10641_1_297

omit g in
@[reducible] noncomputable def ec27162_10641_1_326 :
    Nat :=
  ec27162_10641_1_18 ec27162_10641_1_284

omit g in
@[reducible] noncomputable def ec27162_10641_1_328 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) ec27162_10641_1_313

omit g in
@[reducible] noncomputable def ec27162_10641_1_329 :
    Nat :=
  Nat.add ec27162_10641_1_144 ec27162_10641_1_172

omit g in
@[reducible] noncomputable def ec27162_10641_1_332 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) ec27162_10641_1_321

omit g in
@[reducible] noncomputable def ec27162_10641_1_334 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_10641_1_315

omit g in
@[reducible] noncomputable def ec27162_10641_1_338 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) ec27162_10641_1_311

omit g in
@[reducible] noncomputable def ec27162_10641_1_350 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) ec27162_10641_1_332

omit g in
@[reducible] noncomputable def ec27162_10641_1_351 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) ec27162_10641_1_328

omit g in
@[reducible] noncomputable def ec27162_10641_1_355 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) ec27162_10641_1_338

omit g in
@[reducible] noncomputable def ec27162_10641_1_360 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) ec27162_10641_1_355

omit g in
@[reducible] noncomputable def ec27162_10641_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) ec27162_10641_1_351

omit g in
@[reducible] noncomputable def ec27162_10641_1_367 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) ec27162_10641_1_350

omit g in
@[reducible] noncomputable def ec27162_10641_1_378 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_367

omit g in
@[reducible] noncomputable def ec27162_10641_1_384 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_367

omit g in
@[reducible] noncomputable def ec27162_10641_1_392 :
    Nat :=
  ec27162_10641_1_384 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_398 :
    Nat :=
  ec27162_10641_1_378 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_10641_1_399 :
    Nat :=
  Nat.add ec27162_10641_1_200 ec27162_10641_1_260

omit g in
@[reducible] noncomputable def ec27162_10641_1_416 :
    Nat :=
  Nat.mul (nat_lit 70) ec27162_10641_1_398

omit g in
@[reducible] noncomputable def ec27162_10641_1_417 :
    Nat :=
  ec27162_10641_1_378 ec27162_10641_1_16

omit g in
@[reducible] noncomputable def ec27162_10641_1_427 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_10641_1_398

omit g in
@[reducible] noncomputable def ec27162_10641_1_429 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec27162_10641_1_392

omit g in
@[reducible] noncomputable def ec27162_10641_1_430 :
    Nat :=
  ec27162_10641_1_384 ec27162_10641_1_16

omit g in
@[reducible] noncomputable def ec27162_10641_1_433 :
    Nat :=
  Nat.add ec27162_10641_1_281 ec27162_10641_1_230

omit g in
@[reducible] noncomputable def ec27162_10641_1_437 :
    Nat :=
  ec27162_10641_1_13 ec27162_10641_1_399

omit g in
@[reducible] noncomputable def ec27162_10641_1_446 :
    Nat :=
  ec27162_10641_1_378 ec27162_10641_1_68

omit g in
@[reducible] noncomputable def ec27162_10641_1_450 :
    Nat :=
  ec27162_10641_1_384 ec27162_10641_1_68

omit g in
@[reducible] noncomputable def ec27162_10641_1_452 :
    Nat :=
  Nat.add ec27162_10641_1_257 ec27162_10641_1_289

omit g in
@[reducible] noncomputable def ec27162_10641_1_464 :
    Nat :=
  ec27162_10641_1_21 ec27162_10641_1_427

omit g in
@[reducible] noncomputable def ec27162_10641_1_467 :
    Nat :=
  Nat.add ec27162_10641_1_306 ec27162_10641_1_253

omit g in
@[reducible] noncomputable def ec27162_10641_1_469 :
    Nat :=
  ec27162_10641_1_384 ec27162_10641_1_123

omit g in
@[reducible] noncomputable def ec27162_10641_1_470 :
    Nat :=
  ec27162_10641_1_378 ec27162_10641_1_123

omit g in
@[reducible] noncomputable def ec27162_10641_1_471 :
    Nat :=
  Nat.add ec27162_10641_1_256 ec27162_10641_1_308

omit g in
@[reducible] noncomputable def ec27162_10641_1_490 :
    Nat :=
  ec27162_10641_1_384 ec27162_10641_1_146

omit g in
@[reducible] noncomputable def ec27162_10641_1_494 :
    Nat :=
  ec27162_10641_1_378 ec27162_10641_1_146

omit g in
@[reducible] noncomputable def ec27162_10641_1_498 :
    Nat :=
  Nat.add ec27162_10641_1_295 ec27162_10641_1_319

omit g in
@[reducible] noncomputable def ec27162_10641_1_500 :
    Nat :=
  ec27162_10641_1_18 ec27162_10641_1_471

omit g in
@[reducible] noncomputable def ec27162_10641_1_504 :
    Nat :=
  ec27162_10641_1_378 ec27162_10641_1_194

omit g in
@[reducible] noncomputable def ec27162_10641_1_516 :
    Nat :=
  ec27162_10641_1_384 ec27162_10641_1_194

omit g in
@[reducible] noncomputable def ec27162_10641_1_528 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_10641_1_516

omit g in
@[reducible] noncomputable def ec27162_10641_1_529 :
    Nat :=
  ec27162_10641_1_378 ec27162_10641_1_248

omit g in
@[reducible] noncomputable def ec27162_10641_1_530 :
    Nat :=
  Nat.mul (nat_lit 1) ec27162_10641_1_504

omit g in
@[reducible] noncomputable def ec27162_10641_1_531 :
    Nat :=
  ec27162_10641_1_384 ec27162_10641_1_248

omit g in
@[reducible] noncomputable def ec27162_10641_1_548 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec27162_10641_1_105 ec27162_10641_1_451

omit g in
@[reducible] noncomputable def ec27162_10641_1_553 :
    Nat :=
  ec27162_10641_1_378 ec27162_10641_1_297

omit g in
@[reducible] noncomputable def ec27162_10641_1_558 :
    Nat :=
  ec27162_10641_1_384 ec27162_10641_1_297

omit g in
@[reducible] noncomputable def ec27162_10641_1_566 :
    Nat :=
  ec27162_10641_1_378 ec27162_10641_1_321

omit g in
@[reducible] noncomputable def ec27162_10641_1_569 :
    Nat :=
  ec27162_10641_1_384 ec27162_10641_1_321

omit g in
@[reducible] noncomputable def ec27162_10641_1_577 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec27162_10641_1_80 ec27162_10641_1_510

omit g in
@[reducible] noncomputable def ec27162_10641_1_585 :
    Nat :=
  ec27162_10641_1_378 ec27162_10641_1_332

omit g in
@[reducible] noncomputable def ec27162_10641_1_587 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_10641_1_118 (ec27162_10641_1_502 B K)

omit g in
@[reducible] noncomputable def ec27162_10641_1_589 :
    Nat :=
  ec27162_10641_1_384 ec27162_10641_1_332

omit g in
@[reducible] noncomputable def ec27162_10641_1_596 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec27162_10641_1_66 ec27162_10641_1_540

omit g in
@[reducible] noncomputable def ec27162_10641_1_604 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec27162_10641_1_54 ec27162_10641_1_538

omit g in
@[reducible] noncomputable def ec27162_10641_1_615 :
    Nat :=
  ec27162_10641_1_378 ec27162_10641_1_350

omit g in
@[reducible] noncomputable def ec27162_10641_1_619 :
    Nat :=
  ec27162_10641_1_384 ec27162_10641_1_350

omit g in
@[reducible] noncomputable def ec27162_10641_1_627 :
    Nat :=
  Nat.mul (nat_lit 8) ec27162_10641_1_619

omit g in
@[reducible] noncomputable def ec27162_10641_1_629 :
    Nat :=
  Nat.add ec27162_10641_1_498 ec27162_10641_1_264

omit g in
theorem ec27162_10641_1_651 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80000000012) ec27162_10641_1_108 (ec27162_10641_1_622 K) ec27162_10641_1_108 (ec27162_10641_1_622 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 80000000012) ec27162_10641_1_108 (ec27162_10641_1_622 K)

omit g in
@[reducible] noncomputable def ec27162_10641_1_652 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80000000012) ec27162_10641_1_108 (ec27162_10641_1_622 K)

omit g in
theorem ec27162_10641_1_653 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80000000012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80000000012) ec27162_10641_1_108 (ec27162_10641_1_622 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80000000012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80000000012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80000000012) ec27162_10641_1_108 (ec27162_10641_1_622 K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_108 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 80000000012) ec27162_10641_1_108 (ec27162_10641_1_622 K)

omit g in
theorem ec27162_10641_1_654 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80000000012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80000000012) ec27162_10641_1_108 (ec27162_10641_1_622 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80000000012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80000000012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80000000012) ec27162_10641_1_108 (ec27162_10641_1_622 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_108 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 80000000012) ec27162_10641_1_108 (ec27162_10641_1_622 K)

omit g in
theorem ec27162_10641_1_657 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80000000012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80000000012) ec27162_10641_1_108 (ec27162_10641_1_622 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80000000012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80000000012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80000000012) ec27162_10641_1_108 (ec27162_10641_1_622 K) d t :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 80000000012) ec27162_10641_1_108 (ec27162_10641_1_622 K)

omit g in
theorem ec27162_10641_1_660 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_652 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_652 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_10641_1_652 K)

omit g in
@[reducible] noncomputable def ec27162_10641_1_668 :
    Nat :=
  Nat.add ec27162_10641_1_429 ec27162_10641_1_470

omit g in
theorem ec27162_10641_1_670 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec27162_10641_1_61 ec27162_10641_1_642 ec27162_10641_1_61 ec27162_10641_1_642 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec27162_10641_1_61 ec27162_10641_1_642

omit g in
theorem ec27162_10641_1_671 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec27162_10641_1_61 ec27162_10641_1_642 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec27162_10641_1_61 ec27162_10641_1_642) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_61 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec27162_10641_1_61 ec27162_10641_1_642

omit g in
theorem ec27162_10641_1_674 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec27162_10641_1_61 ec27162_10641_1_642 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec27162_10641_1_61 ec27162_10641_1_642) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_61 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec27162_10641_1_61 ec27162_10641_1_642

omit g in
@[reducible] noncomputable def ec27162_10641_1_675 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec27162_10641_1_61 ec27162_10641_1_642

omit g in
@[reducible] noncomputable def ec27162_10641_1_678 :
    Nat :=
  Nat.add ec27162_10641_1_469 ec27162_10641_1_446

omit g in
@[reducible] noncomputable def ec27162_10641_1_679 :
    Nat :=
  Nat.add ec27162_10641_1_430 ec27162_10641_1_494

omit g in
@[reducible] noncomputable def ec27162_10641_1_681 :
    Nat :=
  ec27162_10641_1_33 ec27162_10641_1_668

omit g in
@[reducible] noncomputable def ec27162_10641_1_687 :
    Nat :=
  ec27162_10641_1_9 ec27162_10641_1_678

omit g in
@[reducible] noncomputable def ec27162_10641_1_689 :
    Nat :=
  ec27162_10641_1_9 ec27162_10641_1_679

omit g in
@[reducible] noncomputable def ec27162_10641_1_690 :
    Nat :=
  Nat.add ec27162_10641_1_528 ec27162_10641_1_416

omit g in
@[reducible] noncomputable def ec27162_10641_1_702 :
    Nat :=
  Nat.add ec27162_10641_1_334 ec27162_10641_1_629

omit g in
@[reducible] noncomputable def ec27162_10641_1_704 :
    Nat :=
  Nat.add ec27162_10641_1_450 ec27162_10641_1_529

omit g in
@[reducible] noncomputable def ec27162_10641_1_705 :
    Nat :=
  Nat.add ec27162_10641_1_417 ec27162_10641_1_553

omit g in
@[reducible] noncomputable def ec27162_10641_1_709 :
    Nat :=
  ec27162_10641_1_9 ec27162_10641_1_704

omit g in
@[reducible] noncomputable def ec27162_10641_1_728 :
    Nat :=
  Nat.add ec27162_10641_1_627 ec27162_10641_1_470

omit g in
@[reducible] noncomputable def ec27162_10641_1_731 :
    Nat :=
  Nat.add ec27162_10641_1_566 ec27162_10641_1_530

omit g in
@[reducible] noncomputable def ec27162_10641_1_737 :
    Nat :=
  ec27162_10641_1_27 ec27162_10641_1_728

omit g in
@[reducible] noncomputable def ec27162_10641_1_741 :
    Nat :=
  Nat.add ec27162_10641_1_585 ec27162_10641_1_553

omit g in
@[reducible] noncomputable def ec27162_10641_1_747 :
    Nat :=
  Nat.add ec27162_10641_1_558 ec27162_10641_1_615

omit g in
@[reducible] noncomputable def ec27162_10641_1_753 :
    Nat :=
  ec27162_10641_1_37 ec27162_10641_1_747

omit g in
theorem ec27162_10641_1_771 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80000000012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80000000012) ec27162_10641_1_167 (ec27162_10641_1_740 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80000000012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80000000012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80000000012) ec27162_10641_1_167 (ec27162_10641_1_740 K J)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_167 d) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 80000000012) ec27162_10641_1_167 (ec27162_10641_1_740 K J)

omit g in
theorem ec27162_10641_1_772 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80000000012) ec27162_10641_1_167 (ec27162_10641_1_740 K J) ec27162_10641_1_167 (ec27162_10641_1_740 K J) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 80000000012) ec27162_10641_1_167 (ec27162_10641_1_740 K J)

omit g in
theorem ec27162_10641_1_773 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80000000012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80000000012) ec27162_10641_1_167 (ec27162_10641_1_740 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80000000012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80000000012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80000000012) ec27162_10641_1_167 (ec27162_10641_1_740 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_167 d) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 80000000012) ec27162_10641_1_167 (ec27162_10641_1_740 K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_775 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80000000012) ec27162_10641_1_167 (ec27162_10641_1_740 K J)

omit g in
theorem ec27162_10641_1_776 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80000000012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80000000012) ec27162_10641_1_167 (ec27162_10641_1_740 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80000000012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80000000012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80000000012) ec27162_10641_1_167 (ec27162_10641_1_740 K J) d t :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 80000000012) ec27162_10641_1_167 (ec27162_10641_1_740 K J)

omit g in
theorem ec27162_10641_1_777 :
    ∀ (K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_775 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_775 K J) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_775 K J) (Nat.add k l) Bool.false :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_10641_1_775 K J)

omit g in
theorem ec27162_10641_1_779 :
    ∀ (K J : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_775 K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_775 K J) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_775 K J) (Nat.add k l) (Bool.or s t) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_10641_1_775 K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_781 :
    Nat :=
  Nat.add ec27162_10641_1_464 ec27162_10641_1_690

omit g in
theorem ec27162_10641_1_789 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800000002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800000002640) ec27162_10641_1_169 (ec27162_10641_1_757 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800000002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800000002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800000002640) ec27162_10641_1_169 (ec27162_10641_1_757 K J)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_169 d) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 800000002640) ec27162_10641_1_169 (ec27162_10641_1_757 K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_790 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800000002640) ec27162_10641_1_169 (ec27162_10641_1_757 K J)

omit g in
theorem ec27162_10641_1_792 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800000002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800000002640) ec27162_10641_1_169 (ec27162_10641_1_757 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800000002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800000002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800000002640) ec27162_10641_1_169 (ec27162_10641_1_757 K J) d t :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 800000002640) ec27162_10641_1_169 (ec27162_10641_1_757 K J)

omit g in
theorem ec27162_10641_1_793 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800000002640) ec27162_10641_1_169 (ec27162_10641_1_757 K J) ec27162_10641_1_169 (ec27162_10641_1_757 K J) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 800000002640) ec27162_10641_1_169 (ec27162_10641_1_757 K J)

omit g in
theorem ec27162_10641_1_794 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800000002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800000002640) ec27162_10641_1_169 (ec27162_10641_1_757 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800000002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800000002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800000002640) ec27162_10641_1_169 (ec27162_10641_1_757 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_169 d) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 800000002640) ec27162_10641_1_169 (ec27162_10641_1_757 K J)

omit g in
theorem ec27162_10641_1_796 :
    ∀ (K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_790 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_790 K J) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_790 K J) (Nat.add k l) Bool.false :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_10641_1_790 K J)

omit g in
theorem ec27162_10641_1_797 :
    ∀ (K J x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_790 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_790 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_10641_1_790 K J)

omit g in
theorem ec27162_10641_1_799 :
    ∀ (K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_790 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_790 K J) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_790 K J) (Nat.add k l) Bool.true :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_10641_1_790 K J)

omit g in
theorem ec27162_10641_1_801 :
    ∀ (K J : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_790 K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_790 K J) (Nat.mul (Nat.succ n) k) s :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_10641_1_790 K J)

omit g in
theorem ec27162_10641_1_802 :
    ∀ (K J : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_790 K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_790 K J) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_790 K J) (Nat.add k l) (Bool.or s t) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_10641_1_790 K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_812 :
    Nat :=
  Nat.add ec27162_10641_1_589 ec27162_10641_1_705

omit g in
@[reducible] noncomputable def ec27162_10641_1_816 :
    Nat :=
  ec27162_10641_1_9 ec27162_10641_1_812

omit g in
@[reducible] noncomputable def ec27162_10641_1_821 :
    Nat :=
  Nat.add ec27162_10641_1_531 ec27162_10641_1_731

omit g in
@[reducible] noncomputable def ec27162_10641_1_829 :
    Nat :=
  ec27162_10641_1_9 ec27162_10641_1_821

omit g in
@[reducible] noncomputable def ec27162_10641_1_835 :
    Nat :=
  Nat.add ec27162_10641_1_569 ec27162_10641_1_741

omit g in
@[reducible] noncomputable def ec27162_10641_1_840 :
    Nat :=
  ec27162_10641_1_9 ec27162_10641_1_835

omit g in
@[reducible] noncomputable def ec27162_10641_1_854 :
    Nat :=
  Nat.add ec27162_10641_1_753 ec27162_10641_1_689

omit g in
theorem ec27162_10641_1_856 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80000000012) ec27162_10641_1_108 (ec27162_10641_1_622 K) ec27162_10641_1_75 (ec27162_10641_1_521 K) :=
  fun (K : Real) ↦ ec27162_10641_1_657 K ec27162_10641_1_75 (ec27162_10641_1_38 K) (ec27162_10641_1_521 K) (ec27162_10641_1_651 K)

omit g in
theorem ec27162_10641_1_864 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec27162_10641_1_61 ec27162_10641_1_642 ec27162_10641_1_4 ec27162_10641_1_222 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec27162_10641_1_61 ec27162_10641_1_642 ec27162_10641_1_4 ec27162_10641_1_522 ec27162_10641_1_222 ec27162_10641_1_670

omit g in
@[reducible] noncomputable def ec27162_10641_1_881 :
    Nat :=
  Nat.add ec27162_10641_1_737 ec27162_10641_1_829

omit g in
@[reducible] noncomputable def ec27162_10641_1_888 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_901 :
    Nat :=
  Nat.add ec27162_10641_1_687 ec27162_10641_1_854

omit g in
@[reducible] noncomputable def ec27162_10641_1_924 :
    Nat :=
  Nat.add ec27162_10641_1_816 ec27162_10641_1_840

omit g in
theorem ec27162_10641_1_925 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80000000012) ec27162_10641_1_108 (ec27162_10641_1_622 K) ec27162_10641_1_24 ec27162_10641_1_202 :=
  fun (K : Real) ↦ ec27162_10641_1_657 K ec27162_10641_1_24 (ec27162_10641_1_344 K) ec27162_10641_1_202 (ec27162_10641_1_856 K)

omit g in
@[reducible] noncomputable def ec27162_10641_1_930 :
    Nat :=
  Nat.add ec27162_10641_1_681 ec27162_10641_1_881

omit g in
theorem ec27162_10641_1_931 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80000000012) ec27162_10641_1_167 (ec27162_10641_1_740 K J) ec27162_10641_1_108 (ec27162_10641_1_711 K J) :=
  fun (K J : Real) ↦ ec27162_10641_1_776 K J ec27162_10641_1_108 (ec27162_10641_1_7 J) (ec27162_10641_1_711 K J) (ec27162_10641_1_772 K J)

omit g in
theorem ec27162_10641_1_937 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800000002640) ec27162_10641_1_169 (ec27162_10641_1_757 K J) ec27162_10641_1_114 ec27162_10641_1_640 :=
  fun (K J : Real) ↦ ec27162_10641_1_792 K J ec27162_10641_1_114 (ec27162_10641_1_436 K J) ec27162_10641_1_640 (ec27162_10641_1_793 K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_967 :
    Nat :=
  Nat.add ec27162_10641_1_709 ec27162_10641_1_924

omit g in
@[reducible] noncomputable def ec27162_10641_1_968 :
    Nat :=
  Nat.add ec27162_10641_1_781 ec27162_10641_1_901

omit g in
theorem ec27162_10641_1_981 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80000000012) ec27162_10641_1_167 (ec27162_10641_1_740 K J) ec27162_10641_1_75 (ec27162_10641_1_602 K J) :=
  fun (K J : Real) ↦ ec27162_10641_1_776 K J ec27162_10641_1_75 (ec27162_10641_1_344 K) (ec27162_10641_1_602 K J) (ec27162_10641_1_931 K J)

omit g in
theorem ec27162_10641_1_982 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800000002640) ec27162_10641_1_169 (ec27162_10641_1_757 K J) ec27162_10641_1_58 ec27162_10641_1_377 :=
  fun (K J : Real) ↦ ec27162_10641_1_792 K J ec27162_10641_1_58 ec27162_10641_1_347 ec27162_10641_1_377 (ec27162_10641_1_937 K J)

omit g in
theorem ec27162_10641_1_1015 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 800000002640) ec27162_10641_1_169 (ec27162_10641_1_757 K J) ec27162_10641_1_31 ec27162_10641_1_197 :=
  fun (K J : Real) ↦ ec27162_10641_1_792 K J ec27162_10641_1_31 ec27162_10641_1_137 ec27162_10641_1_197 (ec27162_10641_1_982 K J)

omit g in
theorem ec27162_10641_1_1016 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80000000012) ec27162_10641_1_167 (ec27162_10641_1_740 K J) ec27162_10641_1_24 ec27162_10641_1_202 :=
  fun (K J : Real) ↦ ec27162_10641_1_776 K J ec27162_10641_1_24 (ec27162_10641_1_436 K J) ec27162_10641_1_202 (ec27162_10641_1_981 K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_1017 :
    Nat :=
  Nat.add ec27162_10641_1_967 ec27162_10641_1_930

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

theorem Pad.stop {x : Mask P} (hx : _root_.OAI.NumberTheory.ABC.Effective.Fold.Tiny (span P 380) x)
    (h : FitsLabel (fun i => central P.s (y i) * x)) :
    CongruentTransport C (fun i => b.enc i (central P.s (y P.star) * x))
      (fun i j => central P.s (y i) * b.mask j) (connFee P) := by
  refine (b.of_enc (x := fun i => central P.s (y i) * x) h).trans (l' := delta P) ?_
  -- Uses centrality to match.
  have comm (i) (u : Mask P) :
      u * (central P.s (y i) * x) = central P.s (y i) * (u * x) := by
    rw [← mul_assoc, ← central_comm, mul_assoc]
  simp_rw [comm]
  exact CongruentTransport.of_match C (b.match_small hx).symm (fun i u => central P.s (y i) * u)

variable (hy : Admissible P y)
include hy

omit hy in
@[reducible] noncomputable def ec27420_2864_1_154 :
    Nat :=
  ec27420_2864_1_153 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_2864_1_206 :
    Nat :=
  ec27420_2864_1_153 ec27420_2864_1_21

omit hy in
@[reducible] noncomputable def ec27420_2864_1_250 :
    Nat :=
  ec27420_2864_1_153 ec27420_2864_1_90

omit hy in
@[reducible] noncomputable def ec27420_2864_1_256 :
    Nat :=
  Nat.mul (nat_lit 100) ec27420_2864_1_250

omit hy in
@[reducible] noncomputable def ec27420_2864_1_414 :
    Nat :=
  Nat.add ec27420_2864_1_230 ec27420_2864_1_256

omit hy in
@[reducible] noncomputable def ec27420_2864_1_436 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec27420_2864_1_414

omit hy in
theorem ec27420_2864_1_536 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec27420_2864_1_132 ec27420_2864_1_488 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec27420_2864_1_132 ec27420_2864_1_488) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_2864_1_132 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec27420_2864_1_132 ec27420_2864_1_488

omit hy in
theorem ec27420_2864_1_538 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec27420_2864_1_132 ec27420_2864_1_488 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec27420_2864_1_132 ec27420_2864_1_488) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_132 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec27420_2864_1_132 ec27420_2864_1_488

omit hy in
theorem ec27420_2864_1_540 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_534 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_534 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27420_2864_1_534

omit hy in
theorem ec27420_2864_1_541 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_534 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27420_2864_1_534 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27420_2864_1_534

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


