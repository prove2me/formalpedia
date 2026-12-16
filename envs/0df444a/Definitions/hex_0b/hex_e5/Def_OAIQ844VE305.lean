-- Prove2me | Definitions.hex_0b.hex_e5.Def_OAIQ844VE305
-- name    : OAIQ844VE305
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:21:34.738487+00:00
-- url     : https://prove2.me/theorems/0be53f4f-59f7-5218-998d-40b4e1477ec7
-- title:
--   Definitions bundle OAIQ844VE305 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 65 declarations of OpenAI's Lean: 5 definitions and 60 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_114`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_121`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_95`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_253`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_287`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE290`, `OAIQ844VE291`, `OAIQ844VE292`, `OAIQ844VE293`, `OAIQ844VE294`, `OAIQ844VE295` and `OAIQ844VE296` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE315`, `OAIQ844VE316`, `OAIQ844VE317`, `OAIQ844VE326`, `OAIQ844VE327` and `OAIQ844VE328`.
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
import Definitions.hex_c1.hex_8c.Def_OAIQ844VE290
import Definitions.hex_51.hex_3a.Def_OAIQ844VE291
import Definitions.hex_6f.hex_d3.Def_OAIQ844VE292
import Definitions.hex_43.hex_0f.Def_OAIQ844VE293
import Definitions.hex_5f.hex_26.Def_OAIQ844VE294
import Definitions.hex_1d.hex_04.Def_OAIQ844VE295
import Definitions.hex_74.hex_52.Def_OAIQ844VE296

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
@[reducible] noncomputable def ec73929_4268_1_95 :
    Nat :=
  ec73929_4268_1_73 ec73929_4268_1_21

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_114 :
    Nat :=
  ec73929_4268_1_73 ec73929_4268_1_56

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_121 :
    Nat :=
  Nat.mul (nat_lit 4) ec73929_4268_1_114

end

/-! ## Single correction -/

omit g [Fact p.Prime] in
theorem ec73929_5836_1_755 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) → Prop} (w : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)), p_1 w → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) p_1 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_5836_1_693 B K H a p ec_h0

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
theorem ec27162_7006_1_2122 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_740 ec27162_7006_1_1130 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_7006_1_740) (Nat.mul n ec27162_7006_1_1130) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2116 A D κ H c B K S ec27162_7006_1_740 ec27162_7006_1_1130

omit g in
theorem ec27162_7006_1_2381 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (ec27162_7006_1_151 H) ec27162_7006_1_1394 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_151 H)) (Nat.add ec27162_7006_1_1368 ec27162_7006_1_1394) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2109 A D κ H c B K S (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_151 H) ec27162_7006_1_1368 ec27162_7006_1_1394 (ec27162_7006_1_2339 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2383 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (ec27162_7006_1_1547 H B K) ec27162_7006_1_1571 → @LE.le.{0} Real Real.instLE (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1547 H B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1366 ec27162_7006_1_1571) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2113 A D κ H c B K S (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1547 H B K) ec27162_7006_1_1366 ec27162_7006_1_1571 (ec27162_7006_1_2340 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2426 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (ec27162_7006_1_1581 A D κ H c B K S) ec27162_7006_1_1692 → @Eq.{1} Real (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1581 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1360 ec27162_7006_1_1692) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2115 A D κ H c B K S (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1581 A D κ H c B K S) ec27162_7006_1_1360 ec27162_7006_1_1692 (ec27162_7006_1_2391 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2450 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (ec27162_7006_1_1601 A D κ H c B K S) ec27162_7006_1_1359 → @LT.lt.{0} Real Real.instLT (ec27162_7006_1_54 B) (ec27162_7006_1_1601 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1349 ec27162_7006_1_1359) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2112 A D κ H c B K S (ec27162_7006_1_54 B) (ec27162_7006_1_1601 A D κ H c B K S) ec27162_7006_1_1349 ec27162_7006_1_1359 (ec27162_7006_1_2423 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2486 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (ec27162_7006_1_220 B K) ec27162_7006_1_1630 → @Eq.{1} Real (ec27162_7006_1_497 B K) (ec27162_7006_1_220 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1332 ec27162_7006_1_1630) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2115 A D κ H c B K S (ec27162_7006_1_497 B K) (ec27162_7006_1_220 B K) ec27162_7006_1_1332 ec27162_7006_1_1630 (ec27162_7006_1_2455 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2499 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_596 H K) ec27162_7006_1_770) ec27162_7006_1_1500 → @LE.le.{0} Real Real.instLE (ec27162_7006_1_782 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_596 H K) ec27162_7006_1_770) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1311 ec27162_7006_1_1500) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2113 A D κ H c B K S (ec27162_7006_1_782 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_596 H K) ec27162_7006_1_770) ec27162_7006_1_1311 ec27162_7006_1_1500 (ec27162_7006_1_2488 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2517 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_47 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_984 ec27162_7006_1_433) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2089 A D κ H c B K S ec27162_7006_1_433 (ec27162_7006_1_47 K) ec27162_7006_1_1444 (ec27162_7006_1_2501 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2524 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (ec27162_7006_1_782 H K) ec27162_7006_1_1315 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1151 B K) (ec27162_7006_1_782 H K)) (Nat.add ec27162_7006_1_1294 ec27162_7006_1_1315) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2109 A D κ H c B K S (ec27162_7006_1_1151 B K) (ec27162_7006_1_782 H K) ec27162_7006_1_1294 ec27162_7006_1_1315 (ec27162_7006_1_2505 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2534 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) ec27162_7006_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_984 ec27162_7006_1_336) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2091 A D κ H c B K S ec27162_7006_1_336 ec27162_7006_1_97 ec27162_7006_1_1350 (ec27162_7006_1_2519 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2537 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (ec27162_7006_1_56 H) ec27162_7006_1_1414 → @LE.le.{0} Real Real.instLE (ec27162_7006_1_47 K) (ec27162_7006_1_56 H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1159 ec27162_7006_1_1414) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2100 A D κ H c B K S (ec27162_7006_1_47 K) (ec27162_7006_1_56 H) ec27162_7006_1_1159 ec27162_7006_1_1414 (ec27162_7006_1_2517 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2543 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_770 ec27162_7006_1_1166 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1445 H B K) ec27162_7006_1_770) (Nat.add ec27162_7006_1_1263 ec27162_7006_1_1166) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2109 A D κ H c B K S (ec27162_7006_1_1445 H B K) ec27162_7006_1_770 ec27162_7006_1_1263 ec27162_7006_1_1166 (ec27162_7006_1_2526 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2544 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (ec27162_7006_1_1428 H B K) ec27162_7006_1_1629 → @LE.le.{0} Real Real.instLE (ec27162_7006_1_1445 H B K) (ec27162_7006_1_1428 H B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1237 ec27162_7006_1_1629) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2113 A D κ H c B K S (ec27162_7006_1_1445 H B K) (ec27162_7006_1_1428 H B K) ec27162_7006_1_1237 ec27162_7006_1_1629 (ec27162_7006_1_2527 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2549 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec27162_7006_1_97) (Nat.mul (nat_lit 256) ec27162_7006_1_1137) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2093 A D κ H c B K S ec27162_7006_1_97 ec27162_7006_1_1137 (nat_lit 256) (ec27162_7006_1_2534 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2550 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_984 ec27162_7006_1_234) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2089 A D κ H c B K S ec27162_7006_1_234 ec27162_7006_1_740 ec27162_7006_1_940 (ec27162_7006_1_2533 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2551 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) ec27162_7006_1_234 ec27162_7006_1_940 :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2092 A D κ H c B K S ec27162_7006_1_234 ec27162_7006_1_740 ec27162_7006_1_940 (ec27162_7006_1_2533 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2558 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (ec27162_7006_1_54 B) ec27162_7006_1_1351 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_47 K) (ec27162_7006_1_54 B)) (Nat.add ec27162_7006_1_1200 ec27162_7006_1_1351) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2109 A D κ H c B K S (ec27162_7006_1_47 K) (ec27162_7006_1_54 B) ec27162_7006_1_1200 ec27162_7006_1_1351 (ec27162_7006_1_2540 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2565 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) ec27162_7006_1_141 ec27162_7006_1_784 :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2092 A D κ H c B K S ec27162_7006_1_141 ec27162_7006_1_86 ec27162_7006_1_784 (ec27162_7006_1_2551 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2567 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec27162_7006_1_740)) (Nat.mul (nat_lit 594) ec27162_7006_1_1098) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2097 A D κ H c B K S ec27162_7006_1_740 ec27162_7006_1_1098 (nat_lit 594) (ec27162_7006_1_2550 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2584 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_151 H)) (Nat.add ec27162_7006_1_1368 ec27162_7006_1_1394) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2381 A D κ H c B K S (ec27162_7006_1_2234 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2587 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) ec27162_7006_1_287 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_984 ec27162_7006_1_46) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2091 A D κ H c B K S ec27162_7006_1_46 ec27162_7006_1_287 ec27162_7006_1_475 (ec27162_7006_1_2565 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2591 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) ec27162_7006_1_180 ec27162_7006_1_1157 → @LE.le.{0} Real Real.instLE ec27162_7006_1_773 ec27162_7006_1_180 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1132 ec27162_7006_1_1157) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2100 A D κ H c B K S ec27162_7006_1_773 ec27162_7006_1_180 ec27162_7006_1_1132 ec27162_7006_1_1157 (ec27162_7006_1_2567 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2594 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 6399)) ec27162_7006_1_1717) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2007 A D κ H c B K S ec27162_7006_1_1717 Bool.false (nat_lit 6399) (ec27162_7006_1_2579 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2610 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) ec27162_7006_1_770 ec27162_7006_1_1142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27162_7006_1_287 ec27162_7006_1_770) (Nat.add ec27162_7006_1_1052 ec27162_7006_1_1142) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2094 A D κ H c B K S ec27162_7006_1_287 ec27162_7006_1_770 ec27162_7006_1_1052 ec27162_7006_1_1142 (ec27162_7006_1_2587 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2619 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec27162_7006_1_740) (Nat.mul (nat_lit 1) ec27162_7006_1_1130) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2122 A D κ H c B K S (nat_lit 1) (ec27162_7006_1_2596 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2620 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_7006_1_47 K) (ec27162_7006_1_56 H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1159 ec27162_7006_1_1414) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2537 A D κ H c B K S (ec27162_7006_1_2091 A D κ H c B K S ec27162_7006_1_934 (ec27162_7006_1_56 H) (ec27162_7006_1_2076 A D κ H c B K S) (ec27162_7006_1_2161 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2621 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1159 ec27162_7006_1_1414) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2620 A D κ H c B K S (ec27162_7006_1_1016 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2637 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1646) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2095 A D κ H c B K S ec27162_7006_1_1646 Bool.false (nat_lit 12799) (ec27162_7006_1_2621 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2650 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_770 ec27162_7006_1_1166 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_596 H K) ec27162_7006_1_770) (Nat.add ec27162_7006_1_1078 ec27162_7006_1_1166) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2109 A D κ H c B K S (ec27162_7006_1_596 H K) ec27162_7006_1_770 ec27162_7006_1_1078 ec27162_7006_1_1166 (ec27162_7006_1_2634 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2651 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (ec27162_7006_1_394 H K) ec27162_7006_1_1670 → @Eq.{1} Real (ec27162_7006_1_596 H K) (ec27162_7006_1_394 H K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1083 ec27162_7006_1_1670) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2115 A D κ H c B K S (ec27162_7006_1_596 H K) (ec27162_7006_1_394 H K) ec27162_7006_1_1083 ec27162_7006_1_1670 (ec27162_7006_1_2633 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2665 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_56 H) (ec27162_7006_1_175 K)) (Nat.add ec27162_7006_1_1440 ec27162_7006_1_1168) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2109 A D κ H c B K S (ec27162_7006_1_56 H) (ec27162_7006_1_175 K) ec27162_7006_1_1440 ec27162_7006_1_1168 (ec27162_7006_1_2107 A D κ H c B K S ec27162_7006_1_958 (ec27162_7006_1_56 H) (ec27162_7006_1_2079 A D κ H c B K S) (ec27162_7006_1_2164 A D κ H c B K S)) (ec27162_7006_1_2577 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2681 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_7006_1_54 B) (ec27162_7006_1_1601 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1349 ec27162_7006_1_1359) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2450 A D κ H c B K S (ec27162_7006_1_2389 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2724 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_47 K) (ec27162_7006_1_54 B)) (Nat.add ec27162_7006_1_1200 ec27162_7006_1_1351) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2558 A D κ H c B K S (ec27162_7006_1_2425 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2727 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1151 B K) (ec27162_7006_1_782 H K)) (Nat.add ec27162_7006_1_1294 ec27162_7006_1_1315) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2524 A D κ H c B K S (ec27162_7006_1_2489 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2728 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1581 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1360 ec27162_7006_1_1692) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2426 A D κ H c B K S (ec27162_7006_1_2584 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2740 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE ec27162_7006_1_773 ec27162_7006_1_180 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1132 ec27162_7006_1_1157) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2591 A D κ H c B K S (ec27162_7006_1_2549 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2741 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1132 ec27162_7006_1_1157) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2740 A D κ H c B K S ec27162_7006_1_518

omit g in
theorem ec27162_7006_1_2744 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1445 H B K) ec27162_7006_1_770) (Nat.add ec27162_7006_1_1263 ec27162_7006_1_1166) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2543 A D κ H c B K S (ec27162_7006_1_2619 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2745 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 49)) ec27162_7006_1_1529) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2095 A D κ H c B K S ec27162_7006_1_1529 Bool.false (nat_lit 49) (ec27162_7006_1_2741 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2747 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27162_7006_1_287 ec27162_7006_1_770) (Nat.add ec27162_7006_1_1052 ec27162_7006_1_1142) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2610 A D κ H c B K S (ec27162_7006_1_2568 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2763 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_782 H K)) (ec27162_7006_1_1006 ec27162_7006_1_658) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1051716) ec27162_7006_1_984 (Nat.add (Nat.add ec27162_7006_1_2080 ec27162_7006_1_2133) (Nat.mul (Nat.succ n) (Nat.add (ec27162_7006_1_1006 ec27162_7006_1_658) (Nat.add ec27162_7006_1_1052 ec27162_7006_1_1142))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (Nat.add ec27162_7006_1_2080 ec27162_7006_1_2133) Bool.true → @LT.lt.{0} Real Real.instLT ec27162_7006_1_900 (ec27162_7006_1_782 H K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) (Nat.add ec27162_7006_1_2080 ec27162_7006_1_2133) ec27162_7006_1_900 (ec27162_7006_1_782 H K) (Nat.add ec27162_7006_1_1052 ec27162_7006_1_1142) (ec27162_7006_1_1006 ec27162_7006_1_658) (ec27162_7006_1_2747 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2769 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_596 H K) ec27162_7006_1_770) (Nat.add ec27162_7006_1_1078 ec27162_7006_1_1166) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2650 A D κ H c B K S (ec27162_7006_1_2619 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2788 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_497 B K) (ec27162_7006_1_220 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1332 ec27162_7006_1_1630) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2486 A D κ H c B K S (ec27162_7006_1_2724 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2793 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_596 H K) (ec27162_7006_1_394 H K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1083 ec27162_7006_1_1670) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2651 A D κ H c B K S (ec27162_7006_1_2665 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2795 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1083 ec27162_7006_1_1670) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2793 A D κ H c B K S (ec27162_7006_1_519 H K (ec27162_7006_1_255 H K (ec27162_7006_1_1020 A D κ H c B K g) (ec27162_7006_1_80 K (ec27162_7006_1_766 A D κ H c B K g))))

omit g in
theorem ec27162_7006_1_2799 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1332 ec27162_7006_1_1630) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2788 A D κ H c B K S (ec27162_7006_1_2144 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2803 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1765) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2117 A D κ H c B K S ec27162_7006_1_1765 Bool.false (nat_lit 12799) (ec27162_7006_1_2795 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2805 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1779) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2117 A D κ H c B K S ec27162_7006_1_1779 Bool.false (nat_lit 12799) (ec27162_7006_1_2799 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2808 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_1819 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1782 ec27162_7006_1_1819) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2114 A D κ H c B K S ec27162_7006_1_1782 ec27162_7006_1_1819 Bool.false Bool.false (ec27162_7006_1_2805 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2810 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_7006_1_1445 H B K) (ec27162_7006_1_1428 H B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1237 ec27162_7006_1_1629) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2544 A D κ H c B K S (ec27162_7006_1_2727 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2813 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1547 H B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1366 ec27162_7006_1_1571) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2383 A D κ H c B K S (ec27162_7006_1_2744 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2815 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1237 ec27162_7006_1_1629) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2810 A D κ H c B K S (ec27162_7006_1_2172 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2817 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1769) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2117 A D κ H c B K S ec27162_7006_1_1769 Bool.false (nat_lit 12799) (ec27162_7006_1_2815 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2818 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_1925 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1774 ec27162_7006_1_1925) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2114 A D κ H c B K S ec27162_7006_1_1774 ec27162_7006_1_1925 Bool.false Bool.false (ec27162_7006_1_2817 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2822 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1051716) ec27162_7006_1_984 (Nat.add (Nat.add ec27162_7006_1_2080 ec27162_7006_1_2133) (Nat.mul (Nat.succ n) (Nat.add (ec27162_7006_1_1006 ec27162_7006_1_658) (Nat.add ec27162_7006_1_1052 ec27162_7006_1_1142))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (Nat.add ec27162_7006_1_2080 ec27162_7006_1_2133) Bool.true → @LT.lt.{0} Real Real.instLT ec27162_7006_1_900 (ec27162_7006_1_782 H K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2763 A D κ H c B K S (ec27162_7006_1_2465 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2823 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1051716) ec27162_7006_1_984 (Nat.add (Nat.add ec27162_7006_1_2080 ec27162_7006_1_2133) (Nat.mul (Nat.succ (nat_lit 12799)) (Nat.add (ec27162_7006_1_1006 ec27162_7006_1_658) (Nat.add ec27162_7006_1_1052 ec27162_7006_1_1142))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (Nat.add ec27162_7006_1_2080 ec27162_7006_1_2133) Bool.true → @LT.lt.{0} Real Real.instLT ec27162_7006_1_900 (ec27162_7006_1_782 H K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2822 A D κ H c B K S (nat_lit 12799)

omit g in
theorem ec27162_7006_1_2824 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (Nat.add ec27162_7006_1_2080 ec27162_7006_1_2133) Bool.true → @LT.lt.{0} Real Real.instLT ec27162_7006_1_900 (ec27162_7006_1_782 H K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2823 A D κ H c B K S (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec27162_7006_1_2826 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_7006_1_782 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_596 H K) ec27162_7006_1_770) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1311 ec27162_7006_1_1500) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2499 A D κ H c B K S (ec27162_7006_1_2769 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_3081 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K) ec27162_7006_1_237 (ec27162_7006_1_1461 H K) :=
  fun (H K : Real) ↦ ec27162_7006_1_2948 H K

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

@[reducible] noncomputable def ec74239_1547_1_253 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1547_1_241 P)

@[reducible] noncomputable def ec74239_1547_1_287 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_278

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


