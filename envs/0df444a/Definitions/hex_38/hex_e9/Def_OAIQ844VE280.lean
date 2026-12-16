-- Prove2me | Definitions.hex_38.hex_e9.Def_OAIQ844VE280
-- name    : OAIQ844VE280
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:53:24.885039+00:00
-- url     : https://prove2.me/theorems/38e9adb8-82c4-5838-8c36-b51a2e59256c
-- title:
--   Definitions bundle OAIQ844VE280 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 65 declarations of OpenAI's Lean: 4 definitions and 61 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_62`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_218`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_254`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_255`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE264`, `OAIQ844VE265`, `OAIQ844VE266` and `OAIQ844VE267` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE291`, `OAIQ844VE293`, `OAIQ844VE294`, `OAIQ844VE295` and `OAIQ844VE296`.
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
import Definitions.hex_6c.hex_fb.Def_OAIQ844VE264
import Definitions.hex_3a.hex_e2.Def_OAIQ844VE265
import Definitions.hex_3f.hex_b4.Def_OAIQ844VE266
import Definitions.hex_c9.hex_a0.Def_OAIQ844VE267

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
@[reducible] noncomputable def ec73929_4268_1_62 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) ec73929_4268_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_57) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec73929_4268_1_57

end

/-! ## Single correction -/

/-! ## Correcting -/

omit g [Fact p.Prime] in
theorem ec73929_6895_1_32 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.nz B K H a

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
theorem ec27162_7006_1_1990 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K) ec27162_7006_1_526 (ec27162_7006_1_1725 H K) :=
  fun (H K : Real) ↦ ec27162_7006_1_1797 H K ec27162_7006_1_526 (ec27162_7006_1_515 H K) (ec27162_7006_1_1725 H K) (ec27162_7006_1_1799 H K)

omit g in
theorem ec27162_7006_1_2082 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S) ec27162_7006_1_11 ec27162_7006_1_406 :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1750 A D κ H c B K S ec27162_7006_1_11 ec27162_7006_1_287 ec27162_7006_1_406 (ec27162_7006_1_2056 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2085 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K) ec27162_7006_1_471 (ec27162_7006_1_1687 H K) :=
  fun (H K : Real) ↦ ec27162_7006_1_1797 H K ec27162_7006_1_471 ec27162_7006_1_89 (ec27162_7006_1_1687 H K) (ec27162_7006_1_1990 H K)

omit g in
theorem ec27162_7006_1_2088 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2091 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1051716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1051716) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_984 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2092 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1051716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1051716) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) d t :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2120 :
    @LT.lt.{0} Real Real.instLT ec27162_7006_1_774 ec27162_7006_1_260 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec27162_7006_1_138 ec27162_7006_1_972 (Nat.add ec27162_7006_1_478 ec27162_7006_1_304) ec27162_7006_1_774 ec27162_7006_1_260 (Nat.mul (nat_lit 10) ec27162_7006_1_354) (Nat.mul (nat_lit 7) ec27162_7006_1_243) (ec27162_7006_1_1082 ec27162_7006_1_740 ec27162_7006_1_354 (nat_lit 10) (ec27162_7006_1_1063 ec27162_7006_1_71 ec27162_7006_1_740 ec27162_7006_1_469 ec27162_7006_1_1068)) (ec27162_7006_1_1086 ec27162_7006_1_157 ec27162_7006_1_243 (nat_lit 7) (ec27162_7006_1_1064 (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec27162_7006_1_1633)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_7006_1_1067 ec27162_7006_1_762 ec27162_7006_1_278 ec27162_7006_1_478 ec27162_7006_1_304 (ec27162_7006_1_1086 ec27162_7006_1_740 ec27162_7006_1_360 (nat_lit 100) (ec27162_7006_1_1064 ec27162_7006_1_71 ec27162_7006_1_740 ec27162_7006_1_469 ec27162_7006_1_1068)) (ec27162_7006_1_1082 ec27162_7006_1_157 ec27162_7006_1_247 (nat_lit 70) (ec27162_7006_1_1063 (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec27162_7006_1_1633)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

omit g in
theorem ec27162_7006_1_2129 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K) ec27162_7006_1_362 (ec27162_7006_1_1562 H K) :=
  fun (H K : Real) ↦ ec27162_7006_1_1797 H K ec27162_7006_1_362 (ec27162_7006_1_753 H K) (ec27162_7006_1_1562 H K) (ec27162_7006_1_2085 H K)

omit g in
theorem ec27162_7006_1_2136 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K) ec27162_7006_1_237 (ec27162_7006_1_1461 H K) :=
  fun (H K : Real) ↦ ec27162_7006_1_1797 H K ec27162_7006_1_237 (ec27162_7006_1_594 H K) (ec27162_7006_1_1461 H K) (ec27162_7006_1_2129 H K)

omit g in
theorem ec27162_7006_1_2148 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S) ec27162_7006_1_867 (ec27162_7006_1_1975 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1997 A D κ H c B K S ec27162_7006_1_867 (ec27162_7006_1_56 H) (ec27162_7006_1_1975 A D κ H c B K S) (ec27162_7006_1_1999 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2150 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K) ec27162_7006_1_134 ec27162_7006_1_960 :=
  fun (H K : Real) ↦ ec27162_7006_1_1797 H K ec27162_7006_1_134 (ec27162_7006_1_1008 H K) ec27162_7006_1_960 (ec27162_7006_1_2136 H K)

omit g in
theorem ec27162_7006_1_2154 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K) ec27162_7006_1_20 ec27162_7006_1_487 :=
  fun (H K : Real) ↦ ec27162_7006_1_1797 H K ec27162_7006_1_20 ec27162_7006_1_740 ec27162_7006_1_487 (ec27162_7006_1_2150 H K)

omit g in
theorem ec27162_7006_1_2158 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K)) ec27162_7006_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_609 (nat_lit 1)) :=
  fun (H K : Real) ↦ ec27162_7006_1_1796 H K (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2800)) (ec27162_7006_1_2154 H K)

omit g in
theorem ec27162_7006_1_2161 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) ec27162_7006_1_965 (ec27162_7006_1_2078 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2092 A D κ H c B K S ec27162_7006_1_965 ec27162_7006_1_85 (ec27162_7006_1_2078 A D κ H c B K S) (ec27162_7006_1_2088 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2162 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S) ec27162_7006_1_827 (ec27162_7006_1_1963 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1997 A D κ H c B K S ec27162_7006_1_827 ec27162_7006_1_94 (ec27162_7006_1_1963 A D κ H c B K S) (ec27162_7006_1_2148 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2177 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S) ec27162_7006_1_805 (ec27162_7006_1_1955 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1997 A D κ H c B K S ec27162_7006_1_805 (ec27162_7006_1_59 A) (ec27162_7006_1_1955 A D κ H c B K S) (ec27162_7006_1_2162 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2185 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) ec27162_7006_1_934 (ec27162_7006_1_2076 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2092 A D κ H c B K S ec27162_7006_1_934 (ec27162_7006_1_56 H) (ec27162_7006_1_2076 A D κ H c B K S) (ec27162_7006_1_2161 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2187 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S) ec27162_7006_1_777 (ec27162_7006_1_1948 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1997 A D κ H c B K S ec27162_7006_1_777 (ec27162_7006_1_451 A H) (ec27162_7006_1_1948 A D κ H c B K S) (ec27162_7006_1_2177 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2194 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S) ec27162_7006_1_733 (ec27162_7006_1_1942 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1997 A D κ H c B K S ec27162_7006_1_733 ec27162_7006_1_89 (ec27162_7006_1_1942 A D κ H c B K S) (ec27162_7006_1_2187 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2196 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) ec27162_7006_1_911 (ec27162_7006_1_2074 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2092 A D κ H c B K S ec27162_7006_1_911 ec27162_7006_1_89 (ec27162_7006_1_2074 A D κ H c B K S) (ec27162_7006_1_2185 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2201 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S) ec27162_7006_1_709 (ec27162_7006_1_1936 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1997 A D κ H c B K S ec27162_7006_1_709 (ec27162_7006_1_151 H) (ec27162_7006_1_1936 A D κ H c B K S) (ec27162_7006_1_2194 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2207 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S) ec27162_7006_1_681 (ec27162_7006_1_1884 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1997 A D κ H c B K S ec27162_7006_1_681 (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1884 A D κ H c B K S) (ec27162_7006_1_2201 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2209 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) ec27162_7006_1_884 (ec27162_7006_1_2055 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2092 A D κ H c B K S ec27162_7006_1_884 (ec27162_7006_1_1125 B K) (ec27162_7006_1_2055 A D κ H c B K S) (ec27162_7006_1_2196 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2211 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S) ec27162_7006_1_604 (ec27162_7006_1_1823 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1997 A D κ H c B K S ec27162_7006_1_604 (ec27162_7006_1_895 B) (ec27162_7006_1_1823 A D κ H c B K S) (ec27162_7006_1_2207 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2215 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S) ec27162_7006_1_563 (ec27162_7006_1_1483 B) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1997 A D κ H c B K S ec27162_7006_1_563 (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1483 B) (ec27162_7006_1_2211 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2220 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) ec27162_7006_1_851 (ec27162_7006_1_2051 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2092 A D κ H c B K S ec27162_7006_1_851 (ec27162_7006_1_151 H) (ec27162_7006_1_2051 A D κ H c B K S) (ec27162_7006_1_2209 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2229 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S)) (ec27162_7006_1_54 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_890 ec27162_7006_1_476) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2001 A D κ H c B K S ec27162_7006_1_476 (ec27162_7006_1_54 B) ec27162_7006_1_1425 (ec27162_7006_1_2215 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2230 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S) ec27162_7006_1_476 ec27162_7006_1_1425 :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1997 A D κ H c B K S ec27162_7006_1_476 (ec27162_7006_1_54 B) ec27162_7006_1_1425 (ec27162_7006_1_2215 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2231 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_54 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_890 ec27162_7006_1_476) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1998 A D κ H c B K S ec27162_7006_1_476 (ec27162_7006_1_54 B) ec27162_7006_1_1425 (ec27162_7006_1_2215 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2242 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) (ec27162_7006_1_1581 A D κ H c B K S) ec27162_7006_1_1531 → @Eq.{1} Real (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1581 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1075 ec27162_7006_1_1531) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2004 A D κ H c B K S (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1581 A D κ H c B K S) ec27162_7006_1_1075 ec27162_7006_1_1531 (ec27162_7006_1_1998 A D κ H c B K S ec27162_7006_1_563 (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1483 B) (ec27162_7006_1_2211 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2249 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S)) ec27162_7006_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_890 ec27162_7006_1_334) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2001 A D κ H c B K S ec27162_7006_1_334 ec27162_7006_1_77 ec27162_7006_1_1317 (ec27162_7006_1_2230 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2250 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S) ec27162_7006_1_334 ec27162_7006_1_1317 :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1997 A D κ H c B K S ec27162_7006_1_334 ec27162_7006_1_77 ec27162_7006_1_1317 (ec27162_7006_1_2230 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2251 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) ec27162_7006_1_94 ec27162_7006_1_1289 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_54 B) ec27162_7006_1_94) (Nat.add ec27162_7006_1_1053 ec27162_7006_1_1289) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2002 A D κ H c B K S (ec27162_7006_1_54 B) ec27162_7006_1_94 ec27162_7006_1_1053 ec27162_7006_1_1289 (ec27162_7006_1_2229 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2255 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1795 H K) (Nat.add ec27162_7006_1_1034 ec27162_7006_1_1443) (Bool.or Bool.true Bool.true) :=
  fun (H K : Real) ↦ ec27162_7006_1_1806 H K ec27162_7006_1_1034 ec27162_7006_1_1443 Bool.true Bool.true (ec27162_7006_1_1804 H K ec27162_7006_1_762 ec27162_7006_1_278 ec27162_7006_1_742 ec27162_7006_1_698 (ec27162_7006_1_1803 H K ec27162_7006_1_740 ec27162_7006_1_701 (nat_lit 100) (ec27162_7006_1_1800 H K ec27162_7006_1_20 ec27162_7006_1_740 ec27162_7006_1_487 (ec27162_7006_1_2150 H K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_7006_1_1795 H K) ec27162_7006_1_157 ec27162_7006_1_656 (nat_lit 70) (ec27162_7006_1_2158 H K)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec27162_7006_1_1806 H K ec27162_7006_1_758 ec27162_7006_1_1226 Bool.true Bool.false (ec27162_7006_1_1801 H K ec27162_7006_1_690 Bool.true (nat_lit 29) (ec27162_7006_1_1804 H K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_157 (nat_lit 0) ec27162_7006_1_656 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_7006_1_1795 H K)) (ec27162_7006_1_2158 H K) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec27162_7006_1_1801 H K ec27162_7006_1_1189 Bool.false (nat_lit 99) (ec27162_7006_1_1805 H K (ec27162_7006_1_594 H K) (ec27162_7006_1_515 H K) ec27162_7006_1_776 ec27162_7006_1_865 (ec27162_7006_1_1800 H K ec27162_7006_1_237 (ec27162_7006_1_594 H K) (ec27162_7006_1_1461 H K) (ec27162_7006_1_2129 H K)) (ec27162_7006_1_1796 H K ec27162_7006_1_526 (ec27162_7006_1_515 H K) (ec27162_7006_1_1725 H K) (ec27162_7006_1_1799 H K)) (ec27162_7006_1_517 H K))))

omit g in
theorem ec27162_7006_1_2256 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) (ec27162_7006_1_1601 A D κ H c B K S) ec27162_7006_1_1072 → @LT.lt.{0} Real Real.instLT (ec27162_7006_1_54 B) (ec27162_7006_1_1601 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1051 ec27162_7006_1_1072) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2009 A D κ H c B K S (ec27162_7006_1_54 B) (ec27162_7006_1_1601 A D κ H c B K S) ec27162_7006_1_1051 ec27162_7006_1_1072 (ec27162_7006_1_2231 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2267 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) ec27162_7006_1_824 (ec27162_7006_1_2029 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2092 A D κ H c B K S ec27162_7006_1_824 (ec27162_7006_1_1017 B K) (ec27162_7006_1_2029 A D κ H c B K S) (ec27162_7006_1_2220 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2275 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S) ec27162_7006_1_222 ec27162_7006_1_888 :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1997 A D κ H c B K S ec27162_7006_1_222 ec27162_7006_1_740 ec27162_7006_1_888 (ec27162_7006_1_2250 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2276 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S)) ec27162_7006_1_740 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_890 ec27162_7006_1_222) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2001 A D κ H c B K S ec27162_7006_1_222 ec27162_7006_1_740 ec27162_7006_1_888 (ec27162_7006_1_2250 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2277 :
    ∀ (H K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1795 H K) ec27162_7006_1_1828 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1795 H K) (Nat.add ec27162_7006_1_1627 ec27162_7006_1_1828) (Bool.or Bool.true Bool.true) :=
  fun (H K : Real) ↦ ec27162_7006_1_1806 H K ec27162_7006_1_1627 ec27162_7006_1_1828 Bool.true Bool.true (ec27162_7006_1_2255 H K)

omit g in
theorem ec27162_7006_1_2295 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_451 A H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_59 A) (ec27162_7006_1_56 H)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1206 ec27162_7006_1_1623) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2004 A D κ H c B K S (ec27162_7006_1_451 A H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_59 A) (ec27162_7006_1_56 H)) ec27162_7006_1_1206 ec27162_7006_1_1623 (ec27162_7006_1_1998 A D κ H c B K S ec27162_7006_1_777 (ec27162_7006_1_451 A H) (ec27162_7006_1_1948 A D κ H c B K S) (ec27162_7006_1_2177 A D κ H c B K S)) (ec27162_7006_1_2002 A D κ H c B K S (ec27162_7006_1_59 A) (ec27162_7006_1_56 H) ec27162_7006_1_1271 ec27162_7006_1_1310 (ec27162_7006_1_2001 A D κ H c B K S ec27162_7006_1_805 (ec27162_7006_1_59 A) (ec27162_7006_1_1955 A D κ H c B K S) (ec27162_7006_1_2162 A D κ H c B K S)) (ec27162_7006_1_2001 A D κ H c B K S ec27162_7006_1_867 (ec27162_7006_1_56 H) (ec27162_7006_1_1975 A D κ H c B K S) (ec27162_7006_1_1999 A D κ H c B K S)))

omit g in
theorem ec27162_7006_1_2297 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_890 ec27162_7006_1_129) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1998 A D κ H c B K S ec27162_7006_1_129 ec27162_7006_1_97 ec27162_7006_1_721 (ec27162_7006_1_2275 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2301 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec27162_7006_1_740) (Nat.mul (nat_lit 1) ec27162_7006_1_991) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2046 A D κ H c B K S (nat_lit 1) (ec27162_7006_1_2276 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2320 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec27162_7006_1_97)) (Nat.mul (nat_lit 2) ec27162_7006_1_973) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2008 A D κ H c B K S ec27162_7006_1_97 ec27162_7006_1_973 (nat_lit 2) (ec27162_7006_1_2297 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2324 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) ec27162_7006_1_793 (ec27162_7006_1_1958 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2092 A D κ H c B K S ec27162_7006_1_793 (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1958 A D κ H c B K S) (ec27162_7006_1_2267 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2335 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_7006_1_59 A) (ec27162_7006_1_895 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1243 ec27162_7006_1_1108) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2006 A D κ H c B K S (ec27162_7006_1_59 A) (ec27162_7006_1_895 B) ec27162_7006_1_1243 ec27162_7006_1_1108 (ec27162_7006_1_1998 A D κ H c B K S ec27162_7006_1_805 (ec27162_7006_1_59 A) (ec27162_7006_1_1955 A D κ H c B K S) (ec27162_7006_1_2162 A D κ H c B K S)) (ec27162_7006_1_2001 A D κ H c B K S ec27162_7006_1_604 (ec27162_7006_1_895 B) (ec27162_7006_1_1823 A D κ H c B K S) (ec27162_7006_1_2207 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2336 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) ec27162_7006_1_77 ec27162_7006_1_1043 → @Eq.{1} Real ec27162_7006_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec27162_7006_1_97) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_983 ec27162_7006_1_1043) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2011 A D κ H c B K S (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec27162_7006_1_97) ec27162_7006_1_77 ec27162_7006_1_983 ec27162_7006_1_1043 (ec27162_7006_1_2320 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2349 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_54 B) ec27162_7006_1_94) (Nat.add ec27162_7006_1_1053 ec27162_7006_1_1289) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2251 A D κ H c B K S (ec27162_7006_1_2001 A D κ H c B K S ec27162_7006_1_827 ec27162_7006_1_94 (ec27162_7006_1_1963 A D κ H c B K S) (ec27162_7006_1_2148 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2360 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) ec27162_7006_1_768 (ec27162_7006_1_1928 H B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2092 A D κ H c B K S ec27162_7006_1_768 (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1928 H B K) (ec27162_7006_1_2324 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2407 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_151 H)) (Nat.add ec27162_7006_1_1136 ec27162_7006_1_1156) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2002 A D κ H c B K S (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_151 H) ec27162_7006_1_1136 ec27162_7006_1_1156 (ec27162_7006_1_2001 A D κ H c B K S ec27162_7006_1_681 (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1884 A D κ H c B K S) (ec27162_7006_1_2201 A D κ H c B K S)) (ec27162_7006_1_2001 A D κ H c B K S ec27162_7006_1_709 (ec27162_7006_1_151 H) (ec27162_7006_1_1936 A D κ H c B K S) (ec27162_7006_1_2194 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2460 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_451 A H) ec27162_7006_1_770) (Nat.add ec27162_7006_1_1201 ec27162_7006_1_1042) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2002 A D κ H c B K S (ec27162_7006_1_451 A H) ec27162_7006_1_770 ec27162_7006_1_1201 ec27162_7006_1_1042 (ec27162_7006_1_2001 A D κ H c B K S ec27162_7006_1_777 (ec27162_7006_1_451 A H) (ec27162_7006_1_1948 A D κ H c B K S) (ec27162_7006_1_2177 A D κ H c B K S)) (ec27162_7006_1_2301 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2511 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_7006_1_54 B) (ec27162_7006_1_1601 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1051 ec27162_7006_1_1072) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2256 A D κ H c B K S (ec27162_7006_1_2001 A D κ H c B K S ec27162_7006_1_563 (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1483 B) (ec27162_7006_1_2211 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2548 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_895 B) (ec27162_7006_1_87 B ec27162_7006_1_94) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1096 ec27162_7006_1_1543) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2004 A D κ H c B K S (ec27162_7006_1_895 B) (ec27162_7006_1_87 B ec27162_7006_1_94) ec27162_7006_1_1096 ec27162_7006_1_1543 (ec27162_7006_1_1998 A D κ H c B K S ec27162_7006_1_604 (ec27162_7006_1_895 B) (ec27162_7006_1_1823 A D κ H c B K S) (ec27162_7006_1_2207 A D κ H c B K S)) (ec27162_7006_1_2349 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2561 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real ec27162_7006_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec27162_7006_1_97) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_983 ec27162_7006_1_1043) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2336 A D κ H c B K S (ec27162_7006_1_2249 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2562 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_983 ec27162_7006_1_1043) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2561 A D κ H c B K S (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

omit g in
theorem ec27162_7006_1_2581 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 6399)) ec27162_7006_1_1455) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2007 A D κ H c B K S ec27162_7006_1_1455 Bool.false (nat_lit 6399) (ec27162_7006_1_2562 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2598 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) ec27162_7006_1_1853 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1462 ec27162_7006_1_1853) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2005 A D κ H c B K S ec27162_7006_1_1462 ec27162_7006_1_1853 Bool.false Bool.true (ec27162_7006_1_2581 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2603 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1581 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1075 ec27162_7006_1_1531) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2242 A D κ H c B K S (ec27162_7006_1_2407 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2611 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_7006_1_1542 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_451 A H) ec27162_7006_1_770) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add ec27162_7006_1_1140 ec27162_7006_1_1502) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2006 A D κ H c B K S (ec27162_7006_1_1542 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_451 A H) ec27162_7006_1_770) ec27162_7006_1_1140 ec27162_7006_1_1502 (ec27162_7006_1_1998 A D κ H c B K S ec27162_7006_1_681 (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1884 A D κ H c B K S) (ec27162_7006_1_2201 A D κ H c B K S)) (ec27162_7006_1_2460 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2936 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt ec27162_7006_1_271 (ec27162_7006_1_2876 A D κ H c S) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_2935 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt ec27162_7006_1_271 (ec27162_7006_1_2876 A D κ H c S)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_271 (ec27162_7006_1_2935 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec27162_7006_1_271 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_715) h

omit g in
theorem ec27162_7006_1_2937 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt ec27162_7006_1_271 (ec27162_7006_1_2876 A D κ H c S) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec27162_7006_1_157) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_2935 A D κ H c S)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt ec27162_7006_1_271 (ec27162_7006_1_2876 A D κ H c S)) ↦ ec27162_7006_1_273 (ec27162_7006_1_2935 A D κ H c S) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.int_rules (ec27162_7006_1_2870 A D κ H c S)).1 (ec27162_7006_1_2936 A D κ H c S h)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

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

@[reducible] noncomputable def ec74239_1547_1_218 :
    Nat :=
  ec74239_1547_1_138 ec74239_1547_1_45

@[reducible] noncomputable def ec74239_1547_1_254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_246

@[reducible] noncomputable def ec74239_1547_1_255 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8286905786221584896033160831753867264) ec74239_1547_1_247

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


