-- Prove2me | Definitions.hex_3a.hex_e2.Def_OAIQ844VE265
-- name    : OAIQ844VE265
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:19:10.093339+00:00
-- url     : https://prove2.me/theorems/3ae284bc-5ff3-547b-8127-cbf5df4dd289
-- title:
--   Definitions bundle OAIQ844VE265 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 74 declarations of OpenAI's Lean: 4 definitions and 70 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_11`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_58`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_246`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_249`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE238`, `OAIQ844VE250` and `OAIQ844VE251` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE277`, `OAIQ844VE278`, `OAIQ844VE279`, `OAIQ844VE280`, `OAIQ844VE281` and `OAIQ844VE283`.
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
import Definitions.hex_2e.hex_fa.Def_OAIQ844VE238
import Definitions.hex_b7.hex_d5.Def_OAIQ844VE250
import Definitions.hex_ab.hex_46.Def_OAIQ844VE251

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
@[reducible] noncomputable def ec73929_4268_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_58 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) ec73929_4268_1_43 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_43) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec73929_4268_1_43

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
theorem ec27162_7006_1_1799 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K) ec27162_7006_1_609 (ec27162_7006_1_1778 H K) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K)

omit g in
theorem ec27162_7006_1_1812 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1550 A D κ H c B K S) → @LE.le.{0} Real Real.instLE (ec27162_7006_1_1550 A D κ H c B K S) (ec27162_7006_1_1527 A D κ H c B K S) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1527 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1550 A D κ H c B K S) (ec27162_7006_1_1527 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1832 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1822 A D κ H c B K S) ec27162_7006_1_223 (ec27162_7006_1_1822 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_382 (ec27162_7006_1_1822 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1834 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1829 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1829 A D κ H c B K S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1829 A D κ H c B K S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_1829 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1856 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1115 A D κ H c S) ec27162_7006_1_27 ec27162_7006_1_457 :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1252 A D κ H c S ec27162_7006_1_27 (ec27162_7006_1_662 A D κ H c S) ec27162_7006_1_457 (ec27162_7006_1_1730 A D κ H c S)

omit g in
theorem ec27162_7006_1_1862 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1115 A D κ H c S)) (ec27162_7006_1_662 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_223 ec27162_7006_1_27) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1255 A D κ H c S ec27162_7006_1_27 (ec27162_7006_1_662 A D κ H c S) ec27162_7006_1_457 (ec27162_7006_1_1730 A D κ H c S)

omit g in
theorem ec27162_7006_1_1889 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1829 A D κ H c B K S) ec27162_7006_1_603 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1829 A D κ H c B K S) ec27162_7006_1_943 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1829 A D κ H c B K S) (Nat.add ec27162_7006_1_603 ec27162_7006_1_943) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1834 A D κ H c B K S ec27162_7006_1_603 ec27162_7006_1_943 Bool.false Bool.false

omit g in
theorem ec27162_7006_1_1892 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1517 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1533 A D κ H c B K S)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec27162_7006_1_1517 A D κ H c B K S) (ec27162_7006_1_1533 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.int_mul (ec27162_7006_1_1417 H B K) (ec27162_7006_1_592 A D κ H c S))

omit g in
theorem ec27162_7006_1_1904 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1115 A D κ H c S)) ec27162_7006_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_223 (nat_lit 1)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1255 A D κ H c S (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec27162_7006_1_1856 A D κ H c S)

omit g in
theorem ec27162_7006_1_1913 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1249 A D κ H c S) (Nat.add ec27162_7006_1_573 (nat_lit 0)) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1274 A D κ H c S ec27162_7006_1_271 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_573 (nat_lit 0) (ec27162_7006_1_1245 A D κ H c S ec27162_7006_1_117 ec27162_7006_1_271 (ec27162_7006_1_917 A D κ H c S) (ec27162_7006_1_1242 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_7006_1_1249 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec27162_7006_1_271 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_715)

omit g in
theorem ec27162_7006_1_1914 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1347 H K) ec27162_7006_1_27 (ec27162_7006_1_832 H K) :=
  fun (H K : Real) ↦ ec27162_7006_1_1402 H K ec27162_7006_1_27 (ec27162_7006_1_594 H K) (ec27162_7006_1_832 H K) (ec27162_7006_1_1816 H K)

omit g in
theorem ec27162_7006_1_1959 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec27162_7006_1_108 (ec27162_7006_1_1259 B K)) (Nat.add ec27162_7006_1_431 ec27162_7006_1_706) Bool.true → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_979 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_221 (ec27162_7006_1_1259 B K) (Nat.add ec27162_7006_1_431 ec27162_7006_1_706) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_979 B K) (nat_lit 0) ec27162_7006_1_242 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_7006_1_1342 B K)) (ec27162_7006_1_1340 B K (nat_lit 1) (ec27162_7006_1_979 B K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec27162_7006_1_1775 B K)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec27162_7006_1_1976 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S) d t :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1977 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_629 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1978 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_629 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1981 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 28) ec27162_7006_1_629 (ec27162_7006_1_1971 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1982 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1980 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1980 A D κ H c B K S) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) (Nat.add k l) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_7006_1_1980 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1983 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_1980 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2013 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 222732412) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 222732412) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_909 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K)

omit g in
theorem ec27162_7006_1_2014 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 222732412) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 222732412) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K)

omit g in
theorem ec27162_7006_1_2015 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 222732412) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 222732412) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_909 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K)

omit g in
theorem ec27162_7006_1_2017 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K) ec27162_7006_1_909 (ec27162_7006_1_1993 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K)

omit g in
theorem ec27162_7006_1_2018 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_7006_1_2016 B K)

omit g in
theorem ec27162_7006_1_2019 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add k l) Bool.true :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_2016 B K)

omit g in
theorem ec27162_7006_1_2020 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add k l) Bool.false :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_7006_1_2016 B K)

omit g in
theorem ec27162_7006_1_2021 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add k l) Bool.false :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_7006_1_2016 B K)

omit g in
theorem ec27162_7006_1_2022 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_7006_1_2016 B K)

omit g in
theorem ec27162_7006_1_2023 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_2016 B K)

omit g in
theorem ec27162_7006_1_2024 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add k l) Bool.false :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_7006_1_2016 B K)

omit g in
theorem ec27162_7006_1_2025 :
    ∀ (B K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.mul (Nat.succ n) k) s :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_7006_1_2016 B K)

omit g in
theorem ec27162_7006_1_2026 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_7006_1_2016 B K)

omit g in
theorem ec27162_7006_1_2027 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_7006_1_2016 B K)

omit g in
theorem ec27162_7006_1_2028 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_7006_1_2016 B K)

omit g in
theorem ec27162_7006_1_2050 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) ec27162_7006_1_1459 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) ec27162_7006_1_1152 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1980 A D κ H c B K S) (Nat.add ec27162_7006_1_1459 ec27162_7006_1_1152) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1983 A D κ H c B K S ec27162_7006_1_1459 ec27162_7006_1_1152 Bool.false Bool.false

omit g in
theorem ec27162_7006_1_2063 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S) d t :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2065 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_887 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2066 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2067 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_887 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2068 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec27162_7006_1_2064 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2069 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add k l) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_7006_1_2064 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2070 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_7006_1_2064 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2071 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_2064 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2072 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2064 A D κ H c B K S) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add k l) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_7006_1_2064 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2149 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K) ec27162_7006_1_885 (ec27162_7006_1_1979 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_2014 B K ec27162_7006_1_885 ec27162_7006_1_92 (ec27162_7006_1_1979 B K) (ec27162_7006_1_2017 B K)

omit g in
theorem ec27162_7006_1_2163 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K) ec27162_7006_1_846 (ec27162_7006_1_1966 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_2014 B K ec27162_7006_1_846 ec27162_7006_1_90 (ec27162_7006_1_1966 B K) (ec27162_7006_1_2149 B K)

omit g in
theorem ec27162_7006_1_2178 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K) ec27162_7006_1_834 (ec27162_7006_1_1957 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_2014 B K ec27162_7006_1_834 ec27162_7006_1_95 (ec27162_7006_1_1957 B K) (ec27162_7006_1_2163 B K)

omit g in
theorem ec27162_7006_1_2190 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K) ec27162_7006_1_807 (ec27162_7006_1_1951 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_2014 B K ec27162_7006_1_807 ec27162_7006_1_101 (ec27162_7006_1_1951 B K) (ec27162_7006_1_2178 B K)

omit g in
theorem ec27162_7006_1_2195 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K) ec27162_7006_1_772 (ec27162_7006_1_1935 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_2014 B K ec27162_7006_1_772 (ec27162_7006_1_1153 B K) (ec27162_7006_1_1935 B K) (ec27162_7006_1_2190 B K)

omit g in
theorem ec27162_7006_1_2202 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K) ec27162_7006_1_749 (ec27162_7006_1_1906 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_2014 B K ec27162_7006_1_749 ec27162_7006_1_975 (ec27162_7006_1_1906 B K) (ec27162_7006_1_2195 B K)

omit g in
theorem ec27162_7006_1_2208 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K) ec27162_7006_1_710 (ec27162_7006_1_1863 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_2014 B K ec27162_7006_1_710 (ec27162_7006_1_1093 B K) (ec27162_7006_1_1863 B K) (ec27162_7006_1_2202 B K)

omit g in
theorem ec27162_7006_1_2212 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K) ec27162_7006_1_663 (ec27162_7006_1_1790 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_2014 B K ec27162_7006_1_663 (ec27162_7006_1_979 B K) (ec27162_7006_1_1790 B K) (ec27162_7006_1_2208 B K)

omit g in
theorem ec27162_7006_1_2216 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K) ec27162_7006_1_620 (ec27162_7006_1_1744 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_2014 B K ec27162_7006_1_620 (ec27162_7006_1_36 B) (ec27162_7006_1_1744 B K) (ec27162_7006_1_2212 B K)

omit g in
theorem ec27162_7006_1_2228 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2016 B K) (ec27162_7006_1_313 B K) ec27162_7006_1_1035 → @Eq.{1} Real (ec27162_7006_1_1003 B K) (ec27162_7006_1_313 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1183 ec27162_7006_1_1035) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2024 B K (ec27162_7006_1_1003 B K) (ec27162_7006_1_313 B K) ec27162_7006_1_1183 ec27162_7006_1_1035 (ec27162_7006_1_2022 B K (ec27162_7006_1_979 B K) ec27162_7006_1_1165 (nat_lit 10) (ec27162_7006_1_2013 B K ec27162_7006_1_663 (ec27162_7006_1_979 B K) (ec27162_7006_1_1790 B K) (ec27162_7006_1_2208 B K)))

omit g in
theorem ec27162_7006_1_2238 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K) ec27162_7006_1_587 (ec27162_7006_1_1722 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_2014 B K ec27162_7006_1_587 (ec27162_7006_1_6 K) (ec27162_7006_1_1722 B K) (ec27162_7006_1_2216 B K)

omit g in
theorem ec27162_7006_1_2260 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K) ec27162_7006_1_437 (ec27162_7006_1_1666 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_2014 B K ec27162_7006_1_437 (ec27162_7006_1_474 B K) (ec27162_7006_1_1666 B K) (ec27162_7006_1_2238 B K)

omit g in
theorem ec27162_7006_1_2288 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K) ec27162_7006_1_344 (ec27162_7006_1_1375 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_2014 B K ec27162_7006_1_344 (ec27162_7006_1_1129 B K) (ec27162_7006_1_1375 B K) (ec27162_7006_1_2260 B K)

omit g in
theorem ec27162_7006_1_2307 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K) ec27162_7006_1_239 ec27162_7006_1_1173 :=
  fun (B K : Real) ↦ ec27162_7006_1_2014 B K ec27162_7006_1_239 (ec27162_7006_1_313 B K) ec27162_7006_1_1173 (ec27162_7006_1_2288 B K)

omit g in
theorem ec27162_7006_1_2322 :
    ∀ (B K : Real), @Eq.{1} Real ec27162_7006_1_975 ec27162_7006_1_101 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1290 ec27162_7006_1_1215) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2021 B K ec27162_7006_1_101 ec27162_7006_1_975 ec27162_7006_1_1290 ec27162_7006_1_1215 (ec27162_7006_1_2013 B K ec27162_7006_1_807 ec27162_7006_1_101 (ec27162_7006_1_1951 B K) (ec27162_7006_1_2178 B K)) (ec27162_7006_1_2015 B K ec27162_7006_1_749 ec27162_7006_1_975 (ec27162_7006_1_1906 B K) (ec27162_7006_1_2195 B K))

omit g in
theorem ec27162_7006_1_2327 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1290 ec27162_7006_1_1215) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2322 B K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec27162_7006_1_951 Bool.false (nat_lit 10000000000) (nat_lit 1) ec27162_7006_1_850)

omit g in
theorem ec27162_7006_1_2330 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K) ec27162_7006_1_124 ec27162_7006_1_785 :=
  fun (B K : Real) ↦ ec27162_7006_1_2014 B K ec27162_7006_1_124 ec27162_7006_1_741 ec27162_7006_1_785 (ec27162_7006_1_2307 B K)

omit g in
theorem ec27162_7006_1_2345 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.mul (Nat.succ (nat_lit 589823)) ec27162_7006_1_1606) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2025 B K ec27162_7006_1_1606 Bool.false (nat_lit 589823) (ec27162_7006_1_2327 B K)

omit g in
theorem ec27162_7006_1_2347 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 222732412) ec27162_7006_1_909 (ec27162_7006_1_1993 B K) ec27162_7006_1_19 ec27162_7006_1_484 :=
  fun (B K : Real) ↦ ec27162_7006_1_2014 B K ec27162_7006_1_19 ec27162_7006_1_297 ec27162_7006_1_484 (ec27162_7006_1_2330 B K)

omit g in
theorem ec27162_7006_1_2356 :
    ∀ (B K : Real), @Eq.{1} Real ec27162_7006_1_101 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27162_7006_1_177 ec27162_7006_1_90) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1656 ec27162_7006_1_1291) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2021 B K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27162_7006_1_177 ec27162_7006_1_90) ec27162_7006_1_101 ec27162_7006_1_1656 ec27162_7006_1_1291 (ec27162_7006_1_2028 B K ec27162_7006_1_177 ec27162_7006_1_90 ec27162_7006_1_1334 ec27162_7006_1_1330 (ec27162_7006_1_2022 B K ec27162_7006_1_95 ec27162_7006_1_1321 (nat_lit 10) (ec27162_7006_1_2013 B K ec27162_7006_1_834 ec27162_7006_1_95 (ec27162_7006_1_1957 B K) (ec27162_7006_1_2163 B K))) (ec27162_7006_1_2013 B K ec27162_7006_1_846 ec27162_7006_1_90 (ec27162_7006_1_1966 B K) (ec27162_7006_1_2149 B K))) (ec27162_7006_1_2015 B K ec27162_7006_1_807 ec27162_7006_1_101 (ec27162_7006_1_1951 B K) (ec27162_7006_1_2178 B K))

omit g in
theorem ec27162_7006_1_2357 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1656 ec27162_7006_1_1291) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2356 B K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

omit g in
theorem ec27162_7006_1_2372 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) ec27162_7006_1_1786 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1620 ec27162_7006_1_1786) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec27162_7006_1_2023 B K ec27162_7006_1_1620 ec27162_7006_1_1786 Bool.false Bool.false (ec27162_7006_1_2345 B K)

omit g in
theorem ec27162_7006_1_2382 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.mul (Nat.succ (nat_lit 589823)) ec27162_7006_1_1781) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2025 B K ec27162_7006_1_1781 Bool.false (nat_lit 589823) (ec27162_7006_1_2357 B K)

omit g in
theorem ec27162_7006_1_2443 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE ec27162_7006_1_975 (ec27162_7006_1_36 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1216 ec27162_7006_1_1139) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2020 B K ec27162_7006_1_975 (ec27162_7006_1_36 B) ec27162_7006_1_1216 ec27162_7006_1_1139 (ec27162_7006_1_2013 B K ec27162_7006_1_749 ec27162_7006_1_975 (ec27162_7006_1_1906 B K) (ec27162_7006_1_2195 B K)) (ec27162_7006_1_2015 B K ec27162_7006_1_620 (ec27162_7006_1_36 B) (ec27162_7006_1_1744 B K) (ec27162_7006_1_2212 B K))

omit g in
theorem ec27162_7006_1_2445 :
    ∀ (B K : Real), @Eq.{1} Real (ec27162_7006_1_1093 B K) (ec27162_7006_1_979 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1185 ec27162_7006_1_1160) Bool.false :=
  fun (B K : Real) ↦ ec27162_7006_1_2024 B K (ec27162_7006_1_1093 B K) (ec27162_7006_1_979 B K) ec27162_7006_1_1185 ec27162_7006_1_1160 (ec27162_7006_1_2013 B K ec27162_7006_1_710 (ec27162_7006_1_1093 B K) (ec27162_7006_1_1863 B K) (ec27162_7006_1_2202 B K)) (ec27162_7006_1_2015 B K ec27162_7006_1_663 (ec27162_7006_1_979 B K) (ec27162_7006_1_1790 B K) (ec27162_7006_1_2208 B K))

omit g in
theorem ec27162_7006_1_2655 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add ec27162_7006_1_1620 ec27162_7006_1_1786) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec27162_7006_1_2372 B K (ec27162_7006_1_2382 B K)

omit g in
theorem ec27162_7006_1_2863 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2016 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ ec27162_7006_1_2023 B K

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

@[reducible] noncomputable def ec74239_1547_1_246 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3634552341260610131957063078772735300) ec74239_1547_1_233

@[reducible] noncomputable def ec74239_1547_1_249 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec74239_1547_1_13) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1547_1_35 (ec74239_1547_1_47 P) ec74239_1547_1_156

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


