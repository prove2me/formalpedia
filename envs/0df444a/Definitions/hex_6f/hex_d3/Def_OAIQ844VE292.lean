-- Prove2me | Definitions.hex_6f.hex_d3.Def_OAIQ844VE292
-- name    : OAIQ844VE292
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:11:43.261962+00:00
-- url     : https://prove2.me/theorems/6fd312fa-28eb-57ba-90f0-370d512d9de1
-- title:
--   Definitions bundle OAIQ844VE292 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 64 declarations of OpenAI's Lean: 4 definitions and 60 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_52`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_56`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_6895_1_61`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1359`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE276`, `OAIQ844VE277`, `OAIQ844VE278`, `OAIQ844VE279` and `OAIQ844VE283` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE300`, `OAIQ844VE303`, `OAIQ844VE304` and `OAIQ844VE305`.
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
import Definitions.hex_9d.hex_b4.Def_OAIQ844VE276
import Definitions.hex_f6.hex_9d.Def_OAIQ844VE277
import Definitions.hex_30.hex_f2.Def_OAIQ844VE278
import Definitions.hex_38.hex_e3.Def_OAIQ844VE279
import Definitions.hex_b6.hex_9e.Def_OAIQ844VE283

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
@[reducible] noncomputable def ec73929_4268_1_52 :
    Nat :=
  Nat.add (nat_lit 0) ec73929_4268_1_44

end

/-! ## Single correction -/

/-! ## Correcting -/

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_56 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → AddMonoid.{0} (@Finsupp.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Finsupp.instAddMonoid.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Nat Nat.instAddMonoid

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_61 :
    (B K H : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H → Nat → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ ec73929_6895_1_20 (ec73929_6895_1_51 B K H a p)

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

omit g in
@[reducible] noncomputable def ec27162_7006_1_1359 :
    Nat :=
  ec27162_7006_1_1046 ec27162_7006_1_792

omit g in
theorem ec27162_7006_1_2139 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_104 B K (ec27162_7006_1_572 A D κ H c B K g) (ec27162_7006_1_2137 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2204 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE ec27162_7006_1_287 (ec27162_7006_1_702 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) (Nat.add ec27162_7006_1_737 ec27162_7006_1_855) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_7006_1_1980 A D κ H c B K S) ec27162_7006_1_287 (ec27162_7006_1_702 A D κ H c S) ec27162_7006_1_737 ec27162_7006_1_855 (ec27162_7006_1_1978 A D κ H c B K S ec27162_7006_1_107 ec27162_7006_1_287 (ec27162_7006_1_1788 A D κ H c B K S) (ec27162_7006_1_2182 A D κ H c B K S)) (ec27162_7006_1_1977 A D κ H c B K S ec27162_7006_1_548 (ec27162_7006_1_702 A D κ H c S) (ec27162_7006_1_1961 A D κ H c B K S) (ec27162_7006_1_1981 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2217 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_1449 H B K) (ec27162_7006_1_1446 H B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) (Nat.add ec27162_7006_1_669 ec27162_7006_1_823) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1982 A D κ H c B K S (ec27162_7006_1_1446 H B K) (ec27162_7006_1_1449 H B K) ec27162_7006_1_669 ec27162_7006_1_823 (ec27162_7006_1_1978 A D κ H c B K S (nat_lit 1) (ec27162_7006_1_1446 H B K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec27162_7006_1_2192 A D κ H c B K S)) (ec27162_7006_1_1977 A D κ H c B K S ec27162_7006_1_494 (ec27162_7006_1_1449 H B K) (ec27162_7006_1_1939 A D κ H c B K S) (ec27162_7006_1_2138 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2224 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) (Nat.add ec27162_7006_1_669 ec27162_7006_1_823) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2217 A D κ H c B K S (ec27162_7006_1_1827 H B K)

omit g in
theorem ec27162_7006_1_2226 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_1527 A D κ H c B K S) (ec27162_7006_1_1550 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) (Nat.add ec27162_7006_1_797 ec27162_7006_1_716) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1982 A D κ H c B K S (ec27162_7006_1_1550 A D κ H c B K S) (ec27162_7006_1_1527 A D κ H c B K S) ec27162_7006_1_797 ec27162_7006_1_716 (ec27162_7006_1_1978 A D κ H c B K S ec27162_7006_1_307 (ec27162_7006_1_1550 A D κ H c B K S) (ec27162_7006_1_1891 A D κ H c B K S) (ec27162_7006_1_2159 A D κ H c B K S)) (ec27162_7006_1_1977 A D κ H c B K S ec27162_7006_1_51 (ec27162_7006_1_1527 A D κ H c B K S) (ec27162_7006_1_1464 H B K) (ec27162_7006_1_2189 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2235 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) (Nat.add ec27162_7006_1_797 ec27162_7006_1_716) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2226 A D κ H c B K S (ec27162_7006_1_1892 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2239 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_1542 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_887 ec27162_7006_1_671) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2067 A D κ H c B K S ec27162_7006_1_671 (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1945 A D κ H c B K S) (ec27162_7006_1_2213 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2252 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) ec27162_7006_1_1077 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) (Nat.add ec27162_7006_1_1080 ec27162_7006_1_1077) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1983 A D κ H c B K S ec27162_7006_1_1080 ec27162_7006_1_1077 Bool.false Bool.false (ec27162_7006_1_2235 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2261 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 28) ec27162_7006_1_629 (Nat.add (Nat.add ec27162_7006_1_1607 ec27162_7006_1_1763) (Nat.mul (Nat.succ n) (Nat.add (ec27162_7006_1_642 ec27162_7006_1_51) (ec27162_7006_1_640 ec27162_7006_1_253))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S)) (Nat.add ec27162_7006_1_1607 ec27162_7006_1_1763) s → @LE.le.{0} Real Real.instLE (ec27162_7006_1_1434 H B K) (ec27162_7006_1_1527 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S) (Nat.add ec27162_7006_1_1607 ec27162_7006_1_1763) (ec27162_7006_1_1434 H B K) (ec27162_7006_1_1527 A D κ H c B K S) (ec27162_7006_1_640 ec27162_7006_1_253) (ec27162_7006_1_642 ec27162_7006_1_51) (ec27162_7006_1_1977 A D κ H c B K S ec27162_7006_1_253 (ec27162_7006_1_1434 H B K) (ec27162_7006_1_1810 A D κ H c B K S) (ec27162_7006_1_2171 A D κ H c B K S)) (ec27162_7006_1_1978 A D κ H c B K S ec27162_7006_1_51 (ec27162_7006_1_1527 A D κ H c B K S) (ec27162_7006_1_1464 H B K) (ec27162_7006_1_2189 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2262 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 28) ec27162_7006_1_629 (Nat.add (Nat.add ec27162_7006_1_1607 ec27162_7006_1_1763) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (ec27162_7006_1_642 ec27162_7006_1_51) (ec27162_7006_1_640 ec27162_7006_1_253))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S)) (Nat.add ec27162_7006_1_1607 ec27162_7006_1_1763) s → @LE.le.{0} Real Real.instLE (ec27162_7006_1_1434 H B K) (ec27162_7006_1_1527 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2261 A D κ H c B K S (nat_lit 0)

omit g in
theorem ec27162_7006_1_2263 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S)) (Nat.add ec27162_7006_1_1607 ec27162_7006_1_1763) s → @LE.le.{0} Real Real.instLE (ec27162_7006_1_1434 H B K) (ec27162_7006_1_1527 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2262 A D κ H c B K S (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec27162_7006_1_2264 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S)) (Nat.add ec27162_7006_1_1607 ec27162_7006_1_1763) Bool.false → @LE.le.{0} Real Real.instLE (ec27162_7006_1_1434 H B K) (ec27162_7006_1_1527 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2263 A D κ H c B K S Bool.false

omit g in
theorem ec27162_7006_1_2268 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_151 H)) ec27162_7006_1_1164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_151 H))) (Nat.add ec27162_7006_1_1133 ec27162_7006_1_1164) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2070 A D κ H c B K S (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_151 H) ec27162_7006_1_1133 ec27162_7006_1_1164 (ec27162_7006_1_2239 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2279 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)) (ec27162_7006_1_1601 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_887 ec27162_7006_1_634) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2065 A D κ H c B K S ec27162_7006_1_634 (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1899 H B K) (ec27162_7006_1_2241 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2280 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_1601 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_887 ec27162_7006_1_634) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2067 A D κ H c B K S ec27162_7006_1_634 (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1899 H B K) (ec27162_7006_1_2241 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2310 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) ec27162_7006_1_277 ec27162_7006_1_962 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1129 B K) ec27162_7006_1_277) (Nat.add ec27162_7006_1_1062 ec27162_7006_1_962) :=
  fun (B K : Real) ↦ ec27162_7006_1_2027 B K (ec27162_7006_1_1129 B K) ec27162_7006_1_277 ec27162_7006_1_1062 ec27162_7006_1_962 (ec27162_7006_1_2287 B K)

omit g in
theorem ec27162_7006_1_2311 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (ec27162_7006_1_906 B) ec27162_7006_1_1057 → @LT.lt.{0} Real Real.instLT (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_906 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1110 ec27162_7006_1_1057) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_2064 A D κ H c B K S) (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_906 B) ec27162_7006_1_1110 ec27162_7006_1_1057 (ec27162_7006_1_2280 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2312 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)) (ec27162_7006_1_1017 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_887 ec27162_7006_1_586) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2065 A D κ H c B K S ec27162_7006_1_586 (ec27162_7006_1_1017 B K) (ec27162_7006_1_1865 H B K) (ec27162_7006_1_2278 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2342 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)) (ec27162_7006_1_906 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_887 ec27162_7006_1_428) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2065 A D κ H c B K S ec27162_7006_1_428 (ec27162_7006_1_906 B) (ec27162_7006_1_1811 H B K) (ec27162_7006_1_2314 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2386 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec27162_7006_1_157) (Nat.mul (nat_lit 1048576) ec27162_7006_1_941) :=
  fun (B K : Real) ↦ ec27162_7006_1_2026 B K ec27162_7006_1_157 ec27162_7006_1_941 (nat_lit 1048576) (ec27162_7006_1_2364 B K)

omit g in
theorem ec27162_7006_1_2396 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_497 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_887 ec27162_7006_1_232) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2067 A D κ H c B K S ec27162_7006_1_232 (ec27162_7006_1_497 B K) (ec27162_7006_1_1745 H B K) (ec27162_7006_1_2374 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2416 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_85) ec27162_7006_1_1190 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_497 B K) ec27162_7006_1_85)) (Nat.add ec27162_7006_1_989 ec27162_7006_1_1190) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2070 A D κ H c B K S (ec27162_7006_1_497 B K) ec27162_7006_1_85 ec27162_7006_1_989 ec27162_7006_1_1190 (ec27162_7006_1_2396 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2482 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1216 ec27162_7006_1_1139) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2443 B K (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec27162_7006_1_951 B (ec27162_7006_1_582 A D κ H c B K g) ec27162_7006_1_2135)

omit g in
theorem ec27162_7006_1_2496 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.mul (Nat.succ (nat_lit 589823)) ec27162_7006_1_1555) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2025 B K ec27162_7006_1_1555 Bool.false (nat_lit 589823) (ec27162_7006_1_2482 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2507 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_151 H))) (Nat.add ec27162_7006_1_1133 ec27162_7006_1_1164) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2268 A D κ H c B K S (ec27162_7006_1_2067 A D κ H c B K S ec27162_7006_1_696 (ec27162_7006_1_151 H) (ec27162_7006_1_1986 A D κ H c B K S) (ec27162_7006_1_2205 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2509 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) ec27162_7006_1_1695 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1570 ec27162_7006_1_1695) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2023 B K ec27162_7006_1_1570 ec27162_7006_1_1695 Bool.false Bool.true (ec27162_7006_1_2496 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2515 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) (Nat.add ec27162_7006_1_1080 ec27162_7006_1_1077) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2252 A D κ H c B K S (ec27162_7006_1_2224 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2522 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (ec27162_7006_1_1601 A D κ H c B K S) ec27162_7006_1_1109 → @Eq.{1} Real (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1581 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1528 ec27162_7006_1_1109) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2069 A D κ H c B K S (ec27162_7006_1_1581 A D κ H c B K S) (ec27162_7006_1_1601 A D κ H c B K S) ec27162_7006_1_1528 ec27162_7006_1_1109 (ec27162_7006_1_2507 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2545 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1093 B K) ec27162_7006_1_157) (Nat.add ec27162_7006_1_1188 ec27162_7006_1_941) :=
  fun (B K : Real) ↦ ec27162_7006_1_2027 B K (ec27162_7006_1_1093 B K) ec27162_7006_1_157 ec27162_7006_1_1188 ec27162_7006_1_941 (ec27162_7006_1_2015 B K ec27162_7006_1_710 (ec27162_7006_1_1093 B K) (ec27162_7006_1_1863 B K) (ec27162_7006_1_2202 B K)) (ec27162_7006_1_2364 B K)

omit g in
theorem ec27162_7006_1_2560 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_497 B K) ec27162_7006_1_85)) (Nat.add ec27162_7006_1_989 ec27162_7006_1_1190) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2416 A D κ H c B K S (ec27162_7006_1_2067 A D κ H c B K S ec27162_7006_1_738 ec27162_7006_1_85 (ec27162_7006_1_1991 A D κ H c B K S) (ec27162_7006_1_2198 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2583 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (ec27162_7006_1_1017 B K) ec27162_7006_1_1085 → @Eq.{1} Real (ec27162_7006_1_1017 B K) (ec27162_7006_1_646 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1487 ec27162_7006_1_1085) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2069 A D κ H c B K S (ec27162_7006_1_646 B K) (ec27162_7006_1_1017 B K) ec27162_7006_1_1487 ec27162_7006_1_1085 (ec27162_7006_1_2560 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2600 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_906 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1110 ec27162_7006_1_1057) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2311 A D κ H c B K S (ec27162_7006_1_2342 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2630 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1129 B K) ec27162_7006_1_277) (Nat.add ec27162_7006_1_1062 ec27162_7006_1_962) :=
  fun (B K : Real) ↦ ec27162_7006_1_2310 B K (ec27162_7006_1_2386 B K)

omit g in
theorem ec27162_7006_1_2632 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) (Nat.add ec27162_7006_1_760 ec27162_7006_1_1480) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1983 A D κ H c B K S ec27162_7006_1_760 ec27162_7006_1_1480 Bool.false Bool.false (ec27162_7006_1_1982 A D κ H c B K S OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_287 (nat_lit 0) ec27162_7006_1_751 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_7006_1_1980 A D κ H c B K S)) (ec27162_7006_1_1977 A D κ H c B K S ec27162_7006_1_107 ec27162_7006_1_287 (ec27162_7006_1_1788 A D κ H c B K S) (ec27162_7006_1_2182 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)) (ec27162_7006_1_2515 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2646 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) ec27162_7006_1_1763 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) (Nat.add ec27162_7006_1_1607 ec27162_7006_1_1763) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1983 A D κ H c B K S ec27162_7006_1_1607 ec27162_7006_1_1763 Bool.false Bool.false (ec27162_7006_1_2632 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2682 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1581 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1528 ec27162_7006_1_1109) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2522 A D κ H c B K S (ec27162_7006_1_2279 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2701 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_7006_1_1153 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1129 B K) ec27162_7006_1_277) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1300 ec27162_7006_1_1452) Bool.true :=
  fun (B K : Real) ↦ ec27162_7006_1_2019 B K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_7006_1_1153 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1129 B K) ec27162_7006_1_277) ec27162_7006_1_1300 ec27162_7006_1_1452 (ec27162_7006_1_2022 B K (ec27162_7006_1_1153 B K) ec27162_7006_1_1266 (nat_lit 65536) (ec27162_7006_1_2013 B K ec27162_7006_1_772 (ec27162_7006_1_1153 B K) (ec27162_7006_1_1935 B K) (ec27162_7006_1_2190 B K))) (ec27162_7006_1_2630 B K)

omit g in
theorem ec27162_7006_1_2702 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1300 ec27162_7006_1_1452) Bool.true :=
  fun (B K : Real) ↦ ec27162_7006_1_2701 B K ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec27162_7006_1_1129 B K)).2.1 (ec27162_7006_1_1113 B K))

omit g in
theorem ec27162_7006_1_2705 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT (ec27162_7006_1_1129 B K) (ec27162_7006_1_1181 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1054 ec27162_7006_1_1477) Bool.true :=
  fun (B K : Real) ↦ ec27162_7006_1_2315 B K (ec27162_7006_1_2545 B K)

omit g in
theorem ec27162_7006_1_2706 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1054 ec27162_7006_1_1477) Bool.true :=
  fun (B K : Real) ↦ ec27162_7006_1_2705 B K (ec27162_7006_1_992 B K)

omit g in
theorem ec27162_7006_1_2709 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.mul (Nat.succ (nat_lit 8)) ec27162_7006_1_1688) Bool.true :=
  fun (B K : Real) ↦ ec27162_7006_1_2025 B K ec27162_7006_1_1688 Bool.true (nat_lit 8) (ec27162_7006_1_2702 B K)

omit g in
theorem ec27162_7006_1_2711 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.mul (Nat.succ (nat_lit 9)) ec27162_7006_1_1672) Bool.true :=
  fun (B K : Real) ↦ ec27162_7006_1_2025 B K ec27162_7006_1_1672 Bool.true (nat_lit 9) (ec27162_7006_1_2706 B K)

omit g in
theorem ec27162_7006_1_2714 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) ec27162_7006_1_1491 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1679 ec27162_7006_1_1491) (Bool.or Bool.true Bool.false) :=
  fun (B K : Real) ↦ ec27162_7006_1_2023 B K ec27162_7006_1_1679 ec27162_7006_1_1491 Bool.true Bool.false (ec27162_7006_1_2711 B K)

omit g in
theorem ec27162_7006_1_2733 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1047 ec27162_7006_1_1435) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec27162_7006_1_2417 B K (ec27162_7006_1_2647 B K)

omit g in
theorem ec27162_7006_1_2773 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1570 ec27162_7006_1_1695) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2509 A D κ H c B K g (ec27162_7006_1_2709 B K)

omit g in
theorem ec27162_7006_1_2778 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) ec27162_7006_1_1929 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1868 ec27162_7006_1_1929) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2023 B K ec27162_7006_1_1868 ec27162_7006_1_1929 Bool.true Bool.true (ec27162_7006_1_2773 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2792 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1679 ec27162_7006_1_1491) (Bool.or Bool.true Bool.false) :=
  fun (B K : Real) ↦ ec27162_7006_1_2714 B K (ec27162_7006_1_2542 B K)

omit g in
theorem ec27162_7006_1_2802 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) ec27162_7006_1_1900 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1837 ec27162_7006_1_1900) (Bool.or Bool.true Bool.false) :=
  fun (B K : Real) ↦ ec27162_7006_1_2023 B K ec27162_7006_1_1837 ec27162_7006_1_1900 Bool.true Bool.false (ec27162_7006_1_2792 B K)

omit g in
theorem ec27162_7006_1_2835 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1837 ec27162_7006_1_1900) (Bool.or Bool.true Bool.false) :=
  fun (B K : Real) ↦ ec27162_7006_1_2802 B K (ec27162_7006_1_2655 B K)

omit g in
theorem ec27162_7006_1_2865 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (ec27162_7006_1_313 B K)) → False :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (ec27162_7006_1_313 B K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K) (Nat.add ec27162_7006_1_2073 ec27162_7006_1_2119) (ec27162_7006_1_2863 B K ec27162_7006_1_2073 ec27162_7006_1_2119 Bool.true Bool.true (ec27162_7006_1_2863 B K ec27162_7006_1_1861 ec27162_7006_1_1974 Bool.true Bool.true (ec27162_7006_1_2863 B K ec27162_7006_1_1642 ec27162_7006_1_1631 Bool.true Bool.false (ec27162_7006_1_2863 B K ec27162_7006_1_1465 ec27162_7006_1_1011 Bool.true Bool.true (ec27162_7006_1_2580 B K (ec27162_7006_1_2864 B K h)) (ec27162_7006_1_2411 B K)) (ec27162_7006_1_2733 B K)) (ec27162_7006_1_2835 B K)) (ec27162_7006_1_2825 A D κ H c B K g (ec27162_7006_1_2778 A D κ H c B K g (ec27162_7006_1_2707 A D κ H c B K g (ec27162_7006_1_2863 B K ec27162_7006_1_1559 ec27162_7006_1_1569 Bool.true Bool.false (ec27162_7006_1_2025 B K ec27162_7006_1_1544 Bool.true (nat_lit 589823) (ec27162_7006_1_2462 B K (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec27162_7006_1_2862 B K) (ec27162_7006_1_2861 B K) (ec27162_7006_1_2864 B K h) (ec27162_7006_1_2142 A D κ H c B K g)))) (ec27162_7006_1_2521 A D κ H c B K g)))))) (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec27162_7006_1_2866 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (ec27162_7006_1_313 B K) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (ec27162_7006_1_313 B K)) (ec27162_7006_1_2865 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2867 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (ec27162_7006_1_313 B K) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ (by have ec_h := (ec27162_7006_1_2866 A D κ H c B K g); (try unfold Nat.ceil Real.semiring Real.partialOrder FloorRing.toFloorSemiring Real.instRing Real.linearOrder Real.instFloorRing HDiv.hDiv instHDiv DivInvMonoid.toDiv Real.instDivInvMonoid OfNat.ofNat instOfNatAtLeastTwo instOfNatNat at ec_h); exact ec_h)

omit g in
theorem ec27162_7006_1_2868 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_868 B) (ec27162_7006_1_1582 A D κ H c B K S)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) (@Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (Real.exp (ec27162_7006_1_241 (ec27162_7006_1_1582 A D κ H c B K S) H)))) → And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (ec27162_7006_1_313 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_868 B) (ec27162_7006_1_1582 A D κ H c B K S)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) (@Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (Real.exp (ec27162_7006_1_241 (ec27162_7006_1_1582 A D κ H c B K S) H))))) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @And.intro (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1129 B K) (ec27162_7006_1_313 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_868 B) (ec27162_7006_1_1582 A D κ H c B K S)) (And (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) (@Eq.{1} Real (ec27162_7006_1_1539 A D κ H c B K S) (Real.exp (ec27162_7006_1_241 (ec27162_7006_1_1582 A D κ H c B K S) H))))) (ec27162_7006_1_2867 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2897 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE ec27162_7006_1_287 (ec27162_7006_1_702 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) (Nat.add ec27162_7006_1_737 ec27162_7006_1_855) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2204 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2904 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1581 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1528 ec27162_7006_1_1109) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2682 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2906 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_906 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1110 ec27162_7006_1_1057) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2600 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2907 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S)) (Nat.add ec27162_7006_1_1607 ec27162_7006_1_1763) Bool.false → @LE.le.{0} Real Real.instLE (ec27162_7006_1_1434 H B K) (ec27162_7006_1_1527 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2264 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2908 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) ec27162_7006_1_1763 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) (Nat.add ec27162_7006_1_1607 ec27162_7006_1_1763) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2646 A D κ H c B K S

omit g in
theorem ec27162_8072_1_525 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_8072_1_290) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_8072_1_290 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_8072_1_290 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec27162_8072_1_290 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_8072_1_290 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 25508) ec27162_8072_1_290

omit g in
theorem ec27162_8072_1_729 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) ec27162_8072_1_490) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec27162_8072_1_490 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec27162_8072_1_490 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 17874000) ec27162_8072_1_490 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec27162_8072_1_490 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 17874000) ec27162_8072_1_490

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end


