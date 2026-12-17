-- Prove2me | Definitions.hex_8a.hex_99.Def_OAIQ844VE452
-- name    : OAIQ844VE452
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T00:55:10.607965+00:00
-- url     : https://prove2.me/theorems/8a9900d0-6a7b-585b-ac71-e941d3feee3c
-- title:
--   Definitions bundle OAIQ844VE452 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 85 declarations of OpenAI's Lean: 36 definitions and 49 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1986`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1992`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_1998`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_2004`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_2018`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_2024`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_2030`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_2036`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1003`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_883`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_903`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_905`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_906`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_907`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_908`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_911`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_918`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_926`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_927`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_928`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_934`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_935`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_936`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_938`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_941`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_942`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_966`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_969`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_977`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_979`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_980`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_983`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_984`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_986`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_999`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_193`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE445`, `OAIQ844VE446` and `OAIQ844VE447` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE460`, `OAIQ844VE461`, `OAIQ844VE462` and `OAIQ844VE463`.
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
import Definitions.hex_24.hex_0f.Def_OAIQ844VE445
import Definitions.hex_bb.hex_14.Def_OAIQ844VE446
import Definitions.hex_cb.hex_cf.Def_OAIQ844VE447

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
@[reducible] noncomputable def ec73929_6895_1_1986 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_330 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1992 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1986 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_1998 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1992 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_2004 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_1998 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_2018 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_235 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_2024 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_2018 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_2030 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_2024 p ec_h0

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_2036 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ ec73929_6895_1_2030 p ec_h0

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
@[reducible] noncomputable def ec27162_10641_1_883 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000098303900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) ec27162_10641_1_285) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000098303900) ec27162_10641_1_285 (ec27162_10641_1_344 K) (ec27162_10641_1_866 B K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_903 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000055705500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_304) :=
  fun (B J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000055705500) ec27162_10641_1_304 (ec27162_10641_1_42 B) (ec27162_10641_1_880 B J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_905 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec27162_10641_1_97) :=
  fun (B K J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec27162_10641_1_97 (ec27162_10641_1_762 B J L) (ec27162_10641_1_838 B K J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_906 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec27162_10641_1_122) :=
  fun (B K J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec27162_10641_1_122 (ec27162_10641_1_762 B J L) (ec27162_10641_1_837 B K J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_907 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000104857500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) ec27162_10641_1_311) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000104857500) ec27162_10641_1_311 (ec27162_10641_1_7 J) (ec27162_10641_1_882 B K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_908 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000098303900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) ec27162_10641_1_313) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000098303900) ec27162_10641_1_313 (ec27162_10641_1_7 J) (ec27162_10641_1_883 B K J)

omit g in
theorem ec27162_10641_1_910 :
    ∀ (B K J : Real) (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L) d t :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_911 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L)

omit g in
theorem ec27162_10641_1_913 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_918 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_926 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000098303900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) ec27162_10641_1_328) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000098303900) ec27162_10641_1_328 (ec27162_10641_1_42 B) (ec27162_10641_1_908 B K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_927 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000104857500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) ec27162_10641_1_338) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000104857500) ec27162_10641_1_338 (ec27162_10641_1_42 B) (ec27162_10641_1_907 B K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_928 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000055705500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_327) :=
  fun (B K J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000055705500) ec27162_10641_1_327 (ec27162_10641_1_229 B K) (ec27162_10641_1_903 B J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_934 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000104857500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000104857500) ec27162_10641_1_355) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000104857500) ec27162_10641_1_355 (ec27162_10641_1_38 K) (ec27162_10641_1_927 B K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_935 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131071000098303900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131071000098303900) ec27162_10641_1_351) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131071000098303900) ec27162_10641_1_351 (ec27162_10641_1_38 K) (ec27162_10641_1_926 B K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_936 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000055705500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_353) :=
  fun (B K J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000055705500) ec27162_10641_1_353 (ec27162_10641_1_38 K) (ec27162_10641_1_928 B K J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_938 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) ec27162_10641_1_248) :=
  fun (B K J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328000) ec27162_10641_1_248 (ec27162_10641_1_768 B J L) (ec27162_10641_1_872 B K J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_941 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 131071000104857500) ec27162_10641_1_360 (ec27162_10641_1_934 B K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_942 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 131071000098303900) ec27162_10641_1_363 (ec27162_10641_1_935 B K J)

omit g in
@[reducible] noncomputable def ec27162_10641_1_966 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000055705500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_361) :=
  fun (B K J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000055705500) ec27162_10641_1_361 (ec27162_10641_1_12 B) (ec27162_10641_1_936 B K J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_969 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) ec27162_10641_1_297) :=
  fun (B K J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328000) ec27162_10641_1_297 (ec27162_10641_1_234 B J) (ec27162_10641_1_938 B K J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_977 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000055705500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_403) :=
  fun (B K J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000055705500) ec27162_10641_1_403 (ec27162_10641_1_436 K J) (ec27162_10641_1_966 B K J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_979 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) ec27162_10641_1_321) :=
  fun (B K J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328000) ec27162_10641_1_321 (ec27162_10641_1_669 B J L) (ec27162_10641_1_969 B K J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_980 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000055705500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_426) :=
  fun (B K J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000055705500) ec27162_10641_1_426 (ec27162_10641_1_344 K) (ec27162_10641_1_977 B K J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_983 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000055705500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) ec27162_10641_1_448) :=
  fun (B K J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000055705500) ec27162_10641_1_448 (ec27162_10641_1_7 J) (ec27162_10641_1_980 B K J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_984 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) ec27162_10641_1_332) :=
  fun (B K J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328000) ec27162_10641_1_332 (ec27162_10641_1_578 B J L) (ec27162_10641_1_979 B K J L)

omit g in
theorem ec27162_10641_1_985 :
    ∀ (B K J : Real) (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000055705500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000055705500) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L) d t :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_986 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L)

omit g in
theorem ec27162_10641_1_988 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L)

omit g in
theorem ec27162_10641_1_989 :
    ∀ (B K J : Real) (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32767000055705500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32767000055705500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32767000055705500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_468 d) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L)

omit g in
theorem ec27162_10641_1_995 :
    ∀ (B K J : Real) (L : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_986 B K J L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_986 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_10641_1_986 B K J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_999 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) ec27162_10641_1_350) :=
  fun (B K J : Real) (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328000) ec27162_10641_1_350 (ec27162_10641_1_149 B J) (ec27162_10641_1_984 B K J L)

omit g in
theorem ec27162_10641_1_1002 :
    ∀ (B K J : Real) (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_367 d) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L)

omit g in
@[reducible] noncomputable def ec27162_10641_1_1003 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L)

omit g in
theorem ec27162_10641_1_1004 :
    ∀ (B K J : Real) (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_367 d) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L)

omit g in
theorem ec27162_10641_1_1005 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L)

omit g in
theorem ec27162_10641_1_1006 :
    ∀ (B K J : Real) (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L) d t :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L)

omit g in
theorem ec27162_10641_1_1007 :
    ∀ (B K J : Real) (L : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_1003 B K J L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_1003 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_10641_1_1003 B K J L)

omit g in
theorem ec27162_10641_1_1010 :
    ∀ (B K J : Real) (L : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_1003 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_1003 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_10641_1_1003 B K J L)

omit g in
theorem ec27162_10641_1_1011 :
    ∀ (B K J : Real) (L : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_1003 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_1003 B K J L) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) (Nat.add k l) Bool.true :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_10641_1_1003 B K J L)

omit g in
theorem ec27162_10641_1_1012 :
    ∀ (B K J : Real) (L : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_1003 B K J L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_1003 B K J L) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_1003 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_10641_1_1003 B K J L)

omit g in
theorem ec27162_10641_1_1024 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L) ec27162_10641_1_122 (ec27162_10641_1_837 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_910 B K J L ec27162_10641_1_122 (ec27162_10641_1_762 B J L) (ec27162_10641_1_837 B K J L) (ec27162_10641_1_913 B K J L)

omit g in
theorem ec27162_10641_1_1030 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L) ec27162_10641_1_77 (ec27162_10641_1_770 B J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_910 B K J L ec27162_10641_1_77 (ec27162_10641_1_413 K J) (ec27162_10641_1_770 B J L) (ec27162_10641_1_1024 B K J L)

omit g in
theorem ec27162_10641_1_1035 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L) ec27162_10641_1_26 (ec27162_10641_1_483 B J) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_910 B K J L ec27162_10641_1_26 (ec27162_10641_1_665 B J L) (ec27162_10641_1_483 B J) (ec27162_10641_1_1030 B K J L)

omit g in
theorem ec27162_10641_1_1037 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L) ec27162_10641_1_448 (ec27162_10641_1_980 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_985 B K J L ec27162_10641_1_448 (ec27162_10641_1_7 J) (ec27162_10641_1_980 B K J L) (ec27162_10641_1_988 B K J L)

omit g in
theorem ec27162_10641_1_1040 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L) ec27162_10641_1_350 (ec27162_10641_1_984 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1006 B K J L ec27162_10641_1_350 (ec27162_10641_1_149 B J) (ec27162_10641_1_984 B K J L) (ec27162_10641_1_1005 B K J L)

omit g in
theorem ec27162_10641_1_1041 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_522 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec27162_10641_1_61 ec27162_10641_1_642 (Nat.add ec27162_10641_1_233 ec27162_10641_1_329) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_522 (nat_lit 0) (ec27162_10641_1_87 ec27162_10641_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec27162_10641_1_675) (ec27162_10641_1_674 ec27162_10641_1_4 ec27162_10641_1_522 ec27162_10641_1_222 ec27162_10641_1_670) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_10641_1_675 ec27162_10641_1_233 ec27162_10641_1_329 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_10641_1_675 ec27162_10641_1_171 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_10641_1_675 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_81 (nat_lit 0) ec27162_10641_1_101 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec27162_10641_1_675) (ec27162_10641_1_671 (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec27162_10641_1_864) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_10641_1_675 ec27162_10641_1_141 ec27162_10641_1_522 ec27162_10641_1_144 ec27162_10641_1_172 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_10641_1_675 ec27162_10641_1_81 ec27162_10641_1_115 (nat_lit 10000000000) (ec27162_10641_1_674 (nat_lit 1) ec27162_10641_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec27162_10641_1_864)) (ec27162_10641_1_671 ec27162_10641_1_4 ec27162_10641_1_522 ec27162_10641_1_222 ec27162_10641_1_670) ec27162_10641_1_717))

omit g in
theorem ec27162_10641_1_1042 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_10641_1_522 B ec27162_10641_1_1041 (ec27162_10641_1_76 H B K h)

omit g in
theorem ec27162_10641_1_1044 :
    ∀ (H B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B J) :=
  fun (H B K : Real) (h : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ (ec27162_10641_1_44 B J).1 (ec27162_10641_1_1042 H B K h) (ec27162_10641_1_198 J hJ)

omit g in
theorem ec27162_10641_1_1054 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L) ec27162_10641_1_426 (ec27162_10641_1_977 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_985 B K J L ec27162_10641_1_426 (ec27162_10641_1_344 K) (ec27162_10641_1_977 B K J L) (ec27162_10641_1_1037 B K J L)

omit g in
theorem ec27162_10641_1_1056 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L) ec27162_10641_1_332 (ec27162_10641_1_979 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1006 B K J L ec27162_10641_1_332 (ec27162_10641_1_578 B J L) (ec27162_10641_1_979 B K J L) (ec27162_10641_1_1040 B K J L)

omit g in
theorem ec27162_10641_1_1061 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L) ec27162_10641_1_403 (ec27162_10641_1_966 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_985 B K J L ec27162_10641_1_403 (ec27162_10641_1_436 K J) (ec27162_10641_1_966 B K J L) (ec27162_10641_1_1054 B K J L)

omit g in
theorem ec27162_10641_1_1062 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L) ec27162_10641_1_321 (ec27162_10641_1_969 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1006 B K J L ec27162_10641_1_321 (ec27162_10641_1_669 B J L) (ec27162_10641_1_969 B K J L) (ec27162_10641_1_1056 B K J L)

omit g in
theorem ec27162_10641_1_1070 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L) ec27162_10641_1_361 (ec27162_10641_1_936 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_985 B K J L ec27162_10641_1_361 (ec27162_10641_1_12 B) (ec27162_10641_1_936 B K J L) (ec27162_10641_1_1061 B K J L)

omit g in
theorem ec27162_10641_1_1073 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L) ec27162_10641_1_297 (ec27162_10641_1_938 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1006 B K J L ec27162_10641_1_297 (ec27162_10641_1_234 B J) (ec27162_10641_1_938 B K J L) (ec27162_10641_1_1062 B K J L)

omit g in
theorem ec27162_10641_1_1078 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L) ec27162_10641_1_353 (ec27162_10641_1_928 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_985 B K J L ec27162_10641_1_353 (ec27162_10641_1_38 K) (ec27162_10641_1_928 B K J L) (ec27162_10641_1_1070 B K J L)

omit g in
theorem ec27162_10641_1_1083 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L) ec27162_10641_1_248 (ec27162_10641_1_872 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1006 B K J L ec27162_10641_1_248 (ec27162_10641_1_768 B J L) (ec27162_10641_1_872 B K J L) (ec27162_10641_1_1073 B K J L)

omit g in
theorem ec27162_10641_1_1084 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L) ec27162_10641_1_327 (ec27162_10641_1_903 B J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_985 B K J L ec27162_10641_1_327 (ec27162_10641_1_229 B K) (ec27162_10641_1_903 B J L) (ec27162_10641_1_1078 B K J L)

omit g in
theorem ec27162_10641_1_1085 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L) ec27162_10641_1_194 (ec27162_10641_1_850 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1006 B K J L ec27162_10641_1_194 ec27162_10641_1_347 (ec27162_10641_1_850 B K J L) (ec27162_10641_1_1083 B K J L)

omit g in
theorem ec27162_10641_1_1086 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L) ec27162_10641_1_304 (ec27162_10641_1_880 B J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_985 B K J L ec27162_10641_1_304 (ec27162_10641_1_42 B) (ec27162_10641_1_880 B J L) (ec27162_10641_1_1084 B K J L)

omit g in
theorem ec27162_10641_1_1087 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L) ec27162_10641_1_146 (ec27162_10641_1_813 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1006 B K J L ec27162_10641_1_146 (ec27162_10641_1_372 B J L) (ec27162_10641_1_813 B K J L) (ec27162_10641_1_1085 B K J L)

omit g in
theorem ec27162_10641_1_1088 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L) ec27162_10641_1_294 (ec27162_10641_1_868 B J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_985 B K J L ec27162_10641_1_294 (ec27162_10641_1_274 B J) (ec27162_10641_1_868 B J L) (ec27162_10641_1_1086 B K J L)

omit g in
theorem ec27162_10641_1_1089 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L)) (ec27162_10641_1_407 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_367 ec27162_10641_1_123) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1004 B K J L ec27162_10641_1_123 (ec27162_10641_1_407 K J) (ec27162_10641_1_722 B K J L) (ec27162_10641_1_1087 B K J L)

omit g in
theorem ec27162_10641_1_1090 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L) ec27162_10641_1_123 (ec27162_10641_1_722 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1006 B K J L ec27162_10641_1_123 (ec27162_10641_1_407 K J) (ec27162_10641_1_722 B K J L) (ec27162_10641_1_1087 B K J L)

omit g in
theorem ec27162_10641_1_1091 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L) ec27162_10641_1_252 (ec27162_10641_1_857 B J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_985 B K J L ec27162_10641_1_252 B (ec27162_10641_1_857 B J L) (ec27162_10641_1_1088 B K J L)

omit g in
theorem ec27162_10641_1_1094 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L) ec27162_10641_1_219 (ec27162_10641_1_844 B J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_985 B K J L ec27162_10641_1_219 (ec27162_10641_1_89 L) (ec27162_10641_1_844 B J L) (ec27162_10641_1_1091 B K J L)

omit g in
theorem ec27162_10641_1_1097 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L) ec27162_10641_1_155 (ec27162_10641_1_755 B J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_985 B K J L ec27162_10641_1_155 ec27162_10641_1_522 (ec27162_10641_1_755 B J L) (ec27162_10641_1_1094 B K J L)

omit g in
theorem ec27162_10641_1_1098 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32767000055705500) ec27162_10641_1_468 (ec27162_10641_1_983 B K J L) ec27162_10641_1_98 (ec27162_10641_1_655 B J) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_985 B K J L ec27162_10641_1_98 (ec27162_10641_1_385 B J L) (ec27162_10641_1_655 B J) (ec27162_10641_1_1097 B K J L)

omit g in
theorem ec27162_10641_1_1111 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_1003 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_10641_1_669 B J L) ec27162_10641_1_373) (Nat.add ec27162_10641_1_566 ec27162_10641_1_530) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1012 B K J L (ec27162_10641_1_669 B J L) ec27162_10641_1_373 ec27162_10641_1_566 ec27162_10641_1_530 (ec27162_10641_1_1004 B K J L ec27162_10641_1_321 (ec27162_10641_1_669 B J L) (ec27162_10641_1_969 B K J L) (ec27162_10641_1_1056 B K J L)) (ec27162_10641_1_1007 B K J L ec27162_10641_1_347 ec27162_10641_1_504 (nat_lit 1) (ec27162_10641_1_1004 B K J L ec27162_10641_1_194 ec27162_10641_1_347 (ec27162_10641_1_850 B K J L) (ec27162_10641_1_1083 B K J L)))

omit g in
theorem ec27162_10641_1_1113 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_986 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec27162_10641_1_347) (Nat.mul (nat_lit 2) ec27162_10641_1_539) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_995 B K J L ec27162_10641_1_347 ec27162_10641_1_539 (nat_lit 2) (ec27162_10641_1_989 B K J L ec27162_10641_1_60 ec27162_10641_1_347 (ec27162_10641_1_422 B J) (ec27162_10641_1_1098 B K J L))

omit g in
theorem ec27162_10641_1_1148 :
    ∀ (B K J : Real) (L : Nat), @LT.lt.{0} Real Real.instLT (ec27162_10641_1_461 K J) (ec27162_10641_1_768 B J L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) (Nat.add ec27162_10641_1_450 ec27162_10641_1_529) Bool.true :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1011 B K J L (ec27162_10641_1_461 K J) (ec27162_10641_1_768 B J L) ec27162_10641_1_450 ec27162_10641_1_529 (ec27162_10641_1_1002 B K J L ec27162_10641_1_68 (ec27162_10641_1_461 K J) (ec27162_10641_1_567 B J L) (ec27162_10641_1_1090 B K J L)) (ec27162_10641_1_1004 B K J L ec27162_10641_1_248 (ec27162_10641_1_768 B J L) (ec27162_10641_1_872 B K J L) (ec27162_10641_1_1073 B K J L))

omit g in
theorem ec27162_10641_1_1176 :
    ∀ (B K J : Real) (L n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3689348814741910328000) ec27162_10641_1_367 (Nat.add (Nat.add ec27162_10641_1_968 ec27162_10641_1_1017) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec27162_10641_1_490) ec27162_10641_1_470)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L)) (Nat.add ec27162_10641_1_968 ec27162_10641_1_1017) s → @LE.le.{0} Real Real.instLE (ec27162_10641_1_407 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27162_10641_1_372 B J L)) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L) (Nat.add ec27162_10641_1_968 ec27162_10641_1_1017) (ec27162_10641_1_407 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27162_10641_1_372 B J L)) ec27162_10641_1_470 (Nat.mul (nat_lit 4) ec27162_10641_1_490) (ec27162_10641_1_1089 B K J L) (ec27162_10641_1_1010 B K J L (ec27162_10641_1_372 B J L) ec27162_10641_1_490 (nat_lit 4) (ec27162_10641_1_1002 B K J L ec27162_10641_1_146 (ec27162_10641_1_372 B J L) (ec27162_10641_1_813 B K J L) (ec27162_10641_1_1085 B K J L)))

omit g in
theorem ec27162_10641_1_1177 :
    ∀ (B K J : Real) (L : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3689348814741910328000) ec27162_10641_1_367 (Nat.add (Nat.add ec27162_10641_1_968 ec27162_10641_1_1017) (Nat.mul (Nat.succ (nat_lit 24)) (Nat.add (Nat.mul (nat_lit 4) ec27162_10641_1_490) ec27162_10641_1_470)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L)) (Nat.add ec27162_10641_1_968 ec27162_10641_1_1017) s → @LE.le.{0} Real Real.instLE (ec27162_10641_1_407 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27162_10641_1_372 B J L)) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1176 B K J L (nat_lit 24)

omit g in
theorem ec27162_10641_1_1178 :
    ∀ (B K J : Real) (L : Nat) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L)) (Nat.add ec27162_10641_1_968 ec27162_10641_1_1017) s → @LE.le.{0} Real Real.instLE (ec27162_10641_1_407 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27162_10641_1_372 B J L)) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1177 B K J L (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec27162_10641_1_1179 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328000) ec27162_10641_1_367 (ec27162_10641_1_999 B K J L)) (Nat.add ec27162_10641_1_968 ec27162_10641_1_1017) Bool.true → @LE.le.{0} Real Real.instLE (ec27162_10641_1_407 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27162_10641_1_372 B J L)) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1178 B K J L Bool.true

omit g in
theorem ec27162_10641_1_1189 :
    ∀ (B K J : Real) (L : Nat), @LT.lt.{0} Real Real.instLT (ec27162_10641_1_768 B J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_10641_1_669 B J L) ec27162_10641_1_373) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_1003 B K J L) (Nat.add ec27162_10641_1_531 ec27162_10641_1_731) Bool.true :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1011 B K J L (ec27162_10641_1_768 B J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_10641_1_669 B J L) ec27162_10641_1_373) ec27162_10641_1_531 ec27162_10641_1_731 (ec27162_10641_1_1002 B K J L ec27162_10641_1_248 (ec27162_10641_1_768 B J L) (ec27162_10641_1_872 B K J L) (ec27162_10641_1_1073 B K J L)) (ec27162_10641_1_1111 B K J L)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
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
@[reducible] noncomputable def ec27420_2864_1_193 :
    Nat :=
  Nat.mul (nat_lit 6400) ec27420_2864_1_154

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


