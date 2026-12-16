-- Prove2me | Definitions.hex_69.hex_84.Def_OAIQ844VE281
-- name    : OAIQ844VE281
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:25:34.393726+00:00
-- url     : https://prove2.me/theorems/69848ac2-a274-52af-976b-3da853f02234
-- title:
--   Definitions bundle OAIQ844VE281 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 79 declarations of OpenAI's Lean: 19 definitions and 60 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_21`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_46`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_56`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1019`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_731`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_742`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_743`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_753`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_754`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_758`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_763`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_769`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_770`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_791`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_801`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_816`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_849`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_874`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_895`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE264`, `OAIQ844VE265` and `OAIQ844VE268` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE291`, `OAIQ844VE294`, `OAIQ844VE296`, `OAIQ844VE297` and `OAIQ844VE298`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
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
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_6c.hex_fb.Def_OAIQ844VE264
import Definitions.hex_3a.hex_e2.Def_OAIQ844VE265
import Definitions.hex_6b.hex_c9.Def_OAIQ844VE268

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
@[reducible] noncomputable def ec73929_4268_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec73929_4268_1_11

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec73929_4268_1_21

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec73929_4268_1_46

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
theorem ec27162_7006_1_2089 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1051716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1051716) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_984 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2093 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_7006_1_2090 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2094 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_7006_1_2090 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2095 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_7006_1_2090 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2096 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add k l) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_7006_1_2090 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2097 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_7006_1_2090 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2098 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_2090 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2100 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add k l) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_7006_1_2090 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2101 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add k l) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_2090 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2105 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1102916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1102916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_1025 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2106 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1102916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1102916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) d t :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2107 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1102916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1102916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_1025 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2108 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2109 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_7006_1_2104 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2112 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add k l) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_2104 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2113 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add k l) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_7006_1_2104 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2114 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_2104 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2115 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add k l) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_7006_1_2104 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2116 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_7006_1_2104 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2117 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_7006_1_2104 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2118 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) ec27162_7006_1_740 ec27162_7006_1_1102 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_7006_1_740) (Nat.mul n ec27162_7006_1_1102) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2093 A D κ H c B K S ec27162_7006_1_740 ec27162_7006_1_1102

omit g in
theorem ec27162_7006_1_2164 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) ec27162_7006_1_995 (ec27162_7006_1_2087 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2106 A D κ H c B K S ec27162_7006_1_995 ec27162_7006_1_85 (ec27162_7006_1_2087 A D κ H c B K S) (ec27162_7006_1_2108 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2186 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) ec27162_7006_1_958 (ec27162_7006_1_2079 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2106 A D κ H c B K S ec27162_7006_1_958 (ec27162_7006_1_56 H) (ec27162_7006_1_2079 A D κ H c B K S) (ec27162_7006_1_2164 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2200 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) ec27162_7006_1_939 (ec27162_7006_1_2077 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2106 A D κ H c B K S ec27162_7006_1_939 ec27162_7006_1_89 (ec27162_7006_1_2077 A D κ H c B K S) (ec27162_7006_1_2186 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2210 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) ec27162_7006_1_918 (ec27162_7006_1_2060 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2106 A D κ H c B K S ec27162_7006_1_918 (ec27162_7006_1_1125 B K) (ec27162_7006_1_2060 A D κ H c B K S) (ec27162_7006_1_2200 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2232 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) ec27162_7006_1_881 (ec27162_7006_1_2057 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2106 A D κ H c B K S ec27162_7006_1_881 (ec27162_7006_1_151 H) (ec27162_7006_1_2057 A D κ H c B K S) (ec27162_7006_1_2210 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2234 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (ec27162_7006_1_151 H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_1025 ec27162_7006_1_881) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2107 A D κ H c B K S ec27162_7006_1_881 (ec27162_7006_1_151 H) (ec27162_7006_1_2057 A D κ H c B K S) (ec27162_7006_1_2210 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2290 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_1017 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_1025 ec27162_7006_1_860) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2105 A D κ H c B K S ec27162_7006_1_860 (ec27162_7006_1_1017 B K) (ec27162_7006_1_2044 A D κ H c B K S) (ec27162_7006_1_2232 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2291 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) ec27162_7006_1_860 (ec27162_7006_1_2044 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2106 A D κ H c B K S ec27162_7006_1_860 (ec27162_7006_1_1017 B K) (ec27162_7006_1_2044 A D κ H c B K S) (ec27162_7006_1_2232 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2339 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (ec27162_7006_1_1542 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_1025 ec27162_7006_1_831) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2107 A D κ H c B K S ec27162_7006_1_831 (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1972 A D κ H c B K S) (ec27162_7006_1_2291 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2340 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_1542 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_1025 ec27162_7006_1_831) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2105 A D κ H c B K S ec27162_7006_1_831 (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1972 A D κ H c B K S) (ec27162_7006_1_2291 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2341 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) ec27162_7006_1_831 (ec27162_7006_1_1972 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2106 A D κ H c B K S ec27162_7006_1_831 (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_1972 A D κ H c B K S) (ec27162_7006_1_2291 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2389 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (ec27162_7006_1_1601 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_1025 ec27162_7006_1_792) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2107 A D κ H c B K S ec27162_7006_1_792 (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1937 H B K) (ec27162_7006_1_2341 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2390 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) ec27162_7006_1_792 (ec27162_7006_1_1937 H B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2106 A D κ H c B K S ec27162_7006_1_792 (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1937 H B K) (ec27162_7006_1_2341 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2391 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_1601 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_1025 ec27162_7006_1_792) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2105 A D κ H c B K S ec27162_7006_1_792 (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_1937 H B K) (ec27162_7006_1_2341 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2423 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_54 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_1025 ec27162_7006_1_763) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2105 A D κ H c B K S ec27162_7006_1_763 (ec27162_7006_1_54 B) (ec27162_7006_1_1930 H B K) (ec27162_7006_1_2390 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2424 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) ec27162_7006_1_763 (ec27162_7006_1_1930 H B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2106 A D κ H c B K S ec27162_7006_1_763 (ec27162_7006_1_54 B) (ec27162_7006_1_1930 H B K) (ec27162_7006_1_2390 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2425 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (ec27162_7006_1_54 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_1025 ec27162_7006_1_763) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2107 A D κ H c B K S ec27162_7006_1_763 (ec27162_7006_1_54 B) (ec27162_7006_1_1930 H B K) (ec27162_7006_1_2390 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2454 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (ec27162_7006_1_497 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_1025 ec27162_7006_1_750) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2107 A D κ H c B K S ec27162_7006_1_750 (ec27162_7006_1_497 B K) (ec27162_7006_1_1920 H B K) (ec27162_7006_1_2424 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2455 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_497 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_1025 ec27162_7006_1_750) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2105 A D κ H c B K S ec27162_7006_1_750 (ec27162_7006_1_497 B K) (ec27162_7006_1_1920 H B K) (ec27162_7006_1_2424 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2456 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) ec27162_7006_1_750 (ec27162_7006_1_1920 H B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2106 A D κ H c B K S ec27162_7006_1_750 (ec27162_7006_1_497 B K) (ec27162_7006_1_1920 H B K) (ec27162_7006_1_2424 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2488 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_782 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_1025 ec27162_7006_1_703) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2105 A D κ H c B K S ec27162_7006_1_703 (ec27162_7006_1_782 H K) (ec27162_7006_1_1890 H B K) (ec27162_7006_1_2456 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2489 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (ec27162_7006_1_782 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_1025 ec27162_7006_1_703) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2107 A D κ H c B K S ec27162_7006_1_703 (ec27162_7006_1_782 H K) (ec27162_7006_1_1890 H B K) (ec27162_7006_1_2456 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2490 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) ec27162_7006_1_703 (ec27162_7006_1_1890 H B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2106 A D κ H c B K S ec27162_7006_1_703 (ec27162_7006_1_782 H K) (ec27162_7006_1_1890 H B K) (ec27162_7006_1_2456 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2504 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) ec27162_7006_1_655 (ec27162_7006_1_1825 H B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2106 A D κ H c B K S ec27162_7006_1_655 (ec27162_7006_1_1151 B K) (ec27162_7006_1_1825 H B K) (ec27162_7006_1_2490 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2505 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (ec27162_7006_1_1151 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_1025 ec27162_7006_1_655) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2107 A D κ H c B K S ec27162_7006_1_655 (ec27162_7006_1_1151 B K) (ec27162_7006_1_1825 H B K) (ec27162_7006_1_2490 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2526 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (ec27162_7006_1_1445 H B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_1025 ec27162_7006_1_611) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2107 A D κ H c B K S ec27162_7006_1_611 (ec27162_7006_1_1445 H B K) (ec27162_7006_1_1635 H K) (ec27162_7006_1_2504 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2527 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_1445 H B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_1025 ec27162_7006_1_611) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2105 A D κ H c B K S ec27162_7006_1_611 (ec27162_7006_1_1445 H B K) (ec27162_7006_1_1635 H K) (ec27162_7006_1_2504 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2528 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) ec27162_7006_1_611 (ec27162_7006_1_1635 H K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2106 A D κ H c B K S ec27162_7006_1_611 (ec27162_7006_1_1445 H B K) (ec27162_7006_1_1635 H K) (ec27162_7006_1_2504 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2539 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) ec27162_7006_1_542 (ec27162_7006_1_1558 H K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2106 A D κ H c B K S ec27162_7006_1_542 (ec27162_7006_1_47 K) (ec27162_7006_1_1558 H K) (ec27162_7006_1_2528 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2540 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (ec27162_7006_1_47 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_1025 ec27162_7006_1_542) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2107 A D κ H c B K S ec27162_7006_1_542 (ec27162_7006_1_47 K) (ec27162_7006_1_1558 H K) (ec27162_7006_1_2528 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2556 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) ec27162_7006_1_448 (ec27162_7006_1_1473 H K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2106 A D κ H c B K S ec27162_7006_1_448 ec27162_7006_1_97 (ec27162_7006_1_1473 H K) (ec27162_7006_1_2539 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2576 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) ec27162_7006_1_335 (ec27162_7006_1_1379 H K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2106 A D κ H c B K S ec27162_7006_1_335 (ec27162_7006_1_175 K) (ec27162_7006_1_1379 H K) (ec27162_7006_1_2556 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2577 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (ec27162_7006_1_175 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_1025 ec27162_7006_1_335) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2107 A D κ H c B K S ec27162_7006_1_335 (ec27162_7006_1_175 K) (ec27162_7006_1_1379 H K) (ec27162_7006_1_2556 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2595 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) ec27162_7006_1_198 (ec27162_7006_1_1026 H K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2106 A D κ H c B K S ec27162_7006_1_198 ec27162_7006_1_740 (ec27162_7006_1_1026 H K) (ec27162_7006_1_2576 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2596 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) ec27162_7006_1_740 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_1025 ec27162_7006_1_198) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2107 A D κ H c B K S ec27162_7006_1_198 ec27162_7006_1_740 (ec27162_7006_1_1026 H K) (ec27162_7006_1_2576 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2615 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S) ec27162_7006_1_136 (ec27162_7006_1_876 H K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2106 A D κ H c B K S ec27162_7006_1_136 ec27162_7006_1_86 (ec27162_7006_1_876 H K) (ec27162_7006_1_2595 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2633 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_7006_1_596 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_1025 ec27162_7006_1_0) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2105 A D κ H c B K S ec27162_7006_1_0 (ec27162_7006_1_596 H K) ec27162_7006_1_414 (ec27162_7006_1_2615 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2634 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1102916) ec27162_7006_1_1025 (ec27162_7006_1_2102 A D κ H c B K S)) (ec27162_7006_1_596 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_1025 ec27162_7006_1_0) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2107 A D κ H c B K S ec27162_7006_1_0 (ec27162_7006_1_596 H K) ec27162_7006_1_414 (ec27162_7006_1_2615 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2982 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_1124 A D κ H c S) ec27162_7006_1_131 (ec27162_7006_1_1124 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1195 A D κ H c S

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- Plan.Point.dvd_S


/-!
# Size and divisibility bounds for the probes

We bound the ℓ¹-norm of each row in terms of the degree, the input radius and
the coefficient norm. The row bound controls the cost of taking linear
combinations of columns. At the target, the degree saving of the first probe
at infinity and the large divisor of the second probe give the required gain.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable (g : JetAgreement)

variable (T : ℕ)

@[reducible] noncomputable def ec24948_3334_1_731 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_697

@[reducible] noncomputable def ec24948_3334_1_742 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_723

@[reducible] noncomputable def ec24948_3334_1_743 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_731

@[reducible] noncomputable def ec24948_3334_1_753 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_734

@[reducible] noncomputable def ec24948_3334_1_754 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_742

@[reducible] noncomputable def ec24948_3334_1_758 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_743

@[reducible] noncomputable def ec24948_3334_1_763 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_758

@[reducible] noncomputable def ec24948_3334_1_769 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_753

@[reducible] noncomputable def ec24948_3334_1_770 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_754

@[reducible] noncomputable def ec24948_3334_1_791 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_769

@[reducible] noncomputable def ec24948_3334_1_801 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_791

@[reducible] noncomputable def ec24948_3334_1_816 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_801

@[reducible] noncomputable def ec24948_3334_1_849 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_816

@[reducible] noncomputable def ec24948_3334_1_874 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_849

@[reducible] noncomputable def ec24948_3334_1_895 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_874

@[reducible] noncomputable def ec24948_3334_1_1019 :
    Nat :=
  ec24948_3334_1_763 ec24948_3334_1_579

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


