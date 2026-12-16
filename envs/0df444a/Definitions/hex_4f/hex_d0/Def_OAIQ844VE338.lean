-- Prove2me | Definitions.hex_4f.hex_d0.Def_OAIQ844VE338
-- name    : OAIQ844VE338
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:35:56.226947+00:00
-- url     : https://prove2.me/theorems/4fd0b177-9332-582c-bb50-ab25badbac31
-- title:
--   Definitions bundle OAIQ844VE338 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 62 declarations of OpenAI's Lean: 2 definitions and 60 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_93`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_303`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE315`, `OAIQ844VE316` and `OAIQ844VE317` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE348`, `OAIQ844VE349`, `OAIQ844VE350` and `OAIQ844VE352`.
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
import Definitions.hex_a1.hex_27.Def_OAIQ844VE315
import Definitions.hex_cc.hex_67.Def_OAIQ844VE316
import Definitions.hex_51.hex_40.Def_OAIQ844VE317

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
@[reducible] noncomputable def ec73929_4268_1_93 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) ec73929_4268_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_89) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec73929_4268_1_89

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
theorem ec27162_8072_1_2850 :
    ∀ (H c B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (H c B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_8072_1_2847 H c B)

omit g in
theorem ec27162_8072_1_2854 :
    ∀ (H c B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add k l) Bool.true :=
  fun (H c B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_2847 H c B)

omit g in
theorem ec27162_8072_1_2857 :
    ∀ (H c B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add k l) Bool.false :=
  fun (H c B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_8072_1_2847 H c B)

omit g in
theorem ec27162_8072_1_2859 :
    ∀ (H c B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H c B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_2847 H c B)

omit g in
theorem ec27162_8072_1_2916 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)

omit g in
theorem ec27162_8072_1_2917 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3221224979734946254848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3221224979734946254848) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) d t :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)

omit g in
theorem ec27162_8072_1_2918 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3221224979734946254848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3221224979734946254848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1647 d) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)

omit g in
theorem ec27162_8072_1_2919 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3221224979734946254848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3221224979734946254848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1647 d) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)

omit g in
theorem ec27162_8072_1_2922 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add k l) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_8072_1_2920 A D κ H c B S)

omit g in
theorem ec27162_8072_1_2923 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_8072_1_2920 A D κ H c B S)

omit g in
theorem ec27162_8072_1_2924 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_2920 A D κ H c B S)

omit g in
theorem ec27162_8072_1_2925 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_2920 A D κ H c B S)

omit g in
theorem ec27162_8072_1_2926 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add k l) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_8072_1_2920 A D κ H c B S)

omit g in
theorem ec27162_8072_1_2927 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_2920 A D κ H c B S)

omit g in
theorem ec27162_8072_1_2928 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_8072_1_2920 A D κ H c B S)

omit g in
theorem ec27162_8072_1_2929 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add k l) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_2920 A D κ H c B S)

omit g in
theorem ec27162_8072_1_2930 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add k l) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_8072_1_2920 A D κ H c B S)

omit g in
theorem ec27162_8072_1_2968 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) ec27162_8072_1_1628 (ec27162_8072_1_2912 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2917 A D κ H c B S ec27162_8072_1_1628 (ec27162_8072_1_1486 H B) (ec27162_8072_1_2912 A D κ H c B S) (ec27162_8072_1_2916 A D κ H c B S)

omit g in
theorem ec27162_8072_1_2978 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) ec27162_8072_1_1580 (ec27162_8072_1_2910 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2917 A D κ H c B S ec27162_8072_1_1580 (ec27162_8072_1_7 c) (ec27162_8072_1_2910 A D κ H c B S) (ec27162_8072_1_2968 A D κ H c B S)

omit g in
theorem ec27162_8072_1_2988 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) ec27162_8072_1_1506 (ec27162_8072_1_2909 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2917 A D κ H c B S ec27162_8072_1_1506 ec27162_8072_1_137 (ec27162_8072_1_2909 A D κ H c B S) (ec27162_8072_1_2978 A D κ H c B S)

omit g in
theorem ec27162_8072_1_2993 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) ec27162_8072_1_1471 (ec27162_8072_1_2905 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2917 A D κ H c B S ec27162_8072_1_1471 (ec27162_8072_1_1556 H B) (ec27162_8072_1_2905 A D κ H c B S) (ec27162_8072_1_2988 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3031 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_8072_1_1696 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1647 ec27162_8072_1_1414) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2918 A D κ H c B S ec27162_8072_1_1414 (ec27162_8072_1_1696 A D κ H c S) (ec27162_8072_1_2902 A D κ H c B S) (ec27162_8072_1_2993 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3032 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) ec27162_8072_1_1414 (ec27162_8072_1_2902 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2917 A D κ H c B S ec27162_8072_1_1414 (ec27162_8072_1_1696 A D κ H c S) (ec27162_8072_1_2902 A D κ H c B S) (ec27162_8072_1_2993 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3063 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) ec27162_8072_1_1379 (ec27162_8072_1_2891 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2917 A D κ H c B S ec27162_8072_1_1379 (ec27162_8072_1_253 c) (ec27162_8072_1_2891 A D κ H c B S) (ec27162_8072_1_3032 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3064 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (ec27162_8072_1_253 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1647 ec27162_8072_1_1379) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2919 A D κ H c B S ec27162_8072_1_1379 (ec27162_8072_1_253 c) (ec27162_8072_1_2891 A D κ H c B S) (ec27162_8072_1_3032 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3065 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_8072_1_253 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1647 ec27162_8072_1_1379) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2918 A D κ H c B S ec27162_8072_1_1379 (ec27162_8072_1_253 c) (ec27162_8072_1_2891 A D κ H c B S) (ec27162_8072_1_3032 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3089 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (ec27162_8072_1_108 H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1647 ec27162_8072_1_1326) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2919 A D κ H c B S ec27162_8072_1_1326 (ec27162_8072_1_108 H) (ec27162_8072_1_2890 A D κ H c B S) (ec27162_8072_1_3063 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3090 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_8072_1_108 H)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1647 ec27162_8072_1_1326) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2918 A D κ H c B S ec27162_8072_1_1326 (ec27162_8072_1_108 H) (ec27162_8072_1_2890 A D κ H c B S) (ec27162_8072_1_3063 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3091 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) ec27162_8072_1_1326 (ec27162_8072_1_2890 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2917 A D κ H c B S ec27162_8072_1_1326 (ec27162_8072_1_108 H) (ec27162_8072_1_2890 A D κ H c B S) (ec27162_8072_1_3063 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3107 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) ec27162_8072_1_1300 (ec27162_8072_1_2886 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2917 A D κ H c B S ec27162_8072_1_1300 (ec27162_8072_1_946 H c) (ec27162_8072_1_2886 A D κ H c B S) (ec27162_8072_1_3091 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3108 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_8072_1_946 H c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1647 ec27162_8072_1_1300) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2918 A D κ H c B S ec27162_8072_1_1300 (ec27162_8072_1_946 H c) (ec27162_8072_1_2886 A D κ H c B S) (ec27162_8072_1_3091 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3109 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (ec27162_8072_1_946 H c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1647 ec27162_8072_1_1300) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2919 A D κ H c B S ec27162_8072_1_1300 (ec27162_8072_1_946 H c) (ec27162_8072_1_2886 A D κ H c B S) (ec27162_8072_1_3091 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3123 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) ec27162_8072_1_1252 (ec27162_8072_1_2869 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2917 A D κ H c B S ec27162_8072_1_1252 (ec27162_8072_1_2096 H B) (ec27162_8072_1_2869 A D κ H c B S) (ec27162_8072_1_3107 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3124 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_8072_1_2096 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1647 ec27162_8072_1_1252) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2918 A D κ H c B S ec27162_8072_1_1252 (ec27162_8072_1_2096 H B) (ec27162_8072_1_2869 A D κ H c B S) (ec27162_8072_1_3107 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3125 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (ec27162_8072_1_2096 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1647 ec27162_8072_1_1252) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2919 A D κ H c B S ec27162_8072_1_1252 (ec27162_8072_1_2096 H B) (ec27162_8072_1_2869 A D κ H c B S) (ec27162_8072_1_3107 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3149 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (ec27162_8072_1_2036 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1647 ec27162_8072_1_1207) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2919 A D κ H c B S ec27162_8072_1_1207 (ec27162_8072_1_2036 A D κ H c S) (ec27162_8072_1_2834 A D κ H c B S) (ec27162_8072_1_3123 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3150 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) ec27162_8072_1_1207 (ec27162_8072_1_2834 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2917 A D κ H c B S ec27162_8072_1_1207 (ec27162_8072_1_2036 A D κ H c S) (ec27162_8072_1_2834 A D κ H c B S) (ec27162_8072_1_3123 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3167 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_8072_1_2546 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1647 ec27162_8072_1_1177) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2918 A D κ H c B S ec27162_8072_1_1177 (ec27162_8072_1_2546 A D κ H c B S) (ec27162_8072_1_2754 A D κ H c B S) (ec27162_8072_1_3150 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3168 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (ec27162_8072_1_2546 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1647 ec27162_8072_1_1177) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2919 A D κ H c B S ec27162_8072_1_1177 (ec27162_8072_1_2546 A D κ H c B S) (ec27162_8072_1_2754 A D κ H c B S) (ec27162_8072_1_3150 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3169 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) ec27162_8072_1_1177 (ec27162_8072_1_2754 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2917 A D κ H c B S ec27162_8072_1_1177 (ec27162_8072_1_2546 A D κ H c B S) (ec27162_8072_1_2754 A D κ H c B S) (ec27162_8072_1_3150 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3177 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) ec27162_8072_1_1153 (ec27162_8072_1_2723 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2917 A D κ H c B S ec27162_8072_1_1153 (ec27162_8072_1_789 H c) (ec27162_8072_1_2723 A D κ H c B S) (ec27162_8072_1_3169 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3178 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (ec27162_8072_1_789 H c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1647 ec27162_8072_1_1153) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2919 A D κ H c B S ec27162_8072_1_1153 (ec27162_8072_1_789 H c) (ec27162_8072_1_2723 A D κ H c B S) (ec27162_8072_1_3169 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3190 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_8072_1_945 H c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1647 ec27162_8072_1_1067) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2918 A D κ H c B S ec27162_8072_1_1067 (ec27162_8072_1_945 H c) (ec27162_8072_1_2687 A D κ H c B S) (ec27162_8072_1_3177 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3191 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) ec27162_8072_1_1067 (ec27162_8072_1_2687 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2917 A D κ H c B S ec27162_8072_1_1067 (ec27162_8072_1_945 H c) (ec27162_8072_1_2687 A D κ H c B S) (ec27162_8072_1_3177 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3200 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_8072_1_153 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1647 ec27162_8072_1_1002) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2918 A D κ H c B S ec27162_8072_1_1002 (ec27162_8072_1_153 B) (ec27162_8072_1_2666 A D κ H c B S) (ec27162_8072_1_3191 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3201 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) ec27162_8072_1_1002 (ec27162_8072_1_2666 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2917 A D κ H c B S ec27162_8072_1_1002 (ec27162_8072_1_153 B) (ec27162_8072_1_2666 A D κ H c B S) (ec27162_8072_1_3191 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3210 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_8072_1_1343 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1647 ec27162_8072_1_897) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2918 A D κ H c B S ec27162_8072_1_897 (ec27162_8072_1_1343 B) (ec27162_8072_1_2588 A D κ H c B S) (ec27162_8072_1_3201 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3211 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) ec27162_8072_1_897 (ec27162_8072_1_2588 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2917 A D κ H c B S ec27162_8072_1_897 (ec27162_8072_1_1343 B) (ec27162_8072_1_2588 A D κ H c B S) (ec27162_8072_1_3201 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3222 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) c (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1647 ec27162_8072_1_697) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2919 A D κ H c B S ec27162_8072_1_697 c (ec27162_8072_1_2556 A D κ H c B S) (ec27162_8072_1_3211 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3223 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) ec27162_8072_1_697 (ec27162_8072_1_2556 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2917 A D κ H c B S ec27162_8072_1_697 c (ec27162_8072_1_2556 A D κ H c B S) (ec27162_8072_1_3211 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3233 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) ec27162_8072_1_535 (ec27162_8072_1_2338 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2917 A D κ H c B S ec27162_8072_1_535 ec27162_8072_1_1493 (ec27162_8072_1_2338 A D κ H c B S) (ec27162_8072_1_3223 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3234 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) ec27162_8072_1_1493 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1647 ec27162_8072_1_535) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2919 A D κ H c B S ec27162_8072_1_535 ec27162_8072_1_1493 (ec27162_8072_1_2338 A D κ H c B S) (ec27162_8072_1_3223 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3239 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1647 ec27162_8072_1_366) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2919 A D κ H c B S ec27162_8072_1_366 B (ec27162_8072_1_2296 A D κ H c S) (ec27162_8072_1_3233 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3240 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) ec27162_8072_1_366 (ec27162_8072_1_2296 A D κ H c S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2917 A D κ H c B S ec27162_8072_1_366 B (ec27162_8072_1_2296 A D κ H c S) (ec27162_8072_1_3233 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3249 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) ec27162_8072_1_174 ec27162_8072_1_1503 :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2917 A D κ H c B S ec27162_8072_1_174 (ec27162_8072_1_1671 A D κ H c S) ec27162_8072_1_1503 (ec27162_8072_1_3240 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3250 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (ec27162_8072_1_1671 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1647 ec27162_8072_1_174) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2919 A D κ H c B S ec27162_8072_1_174 (ec27162_8072_1_1671 A D κ H c S) ec27162_8072_1_1503 (ec27162_8072_1_3240 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3254 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) ec27162_8072_1_1179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1647 ec27162_8072_1_76) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2919 A D κ H c B S ec27162_8072_1_76 ec27162_8072_1_1179 ec27162_8072_1_688 (ec27162_8072_1_3249 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3256 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S) ec27162_8072_1_76 ec27162_8072_1_688 :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2917 A D κ H c B S ec27162_8072_1_76 ec27162_8072_1_1179 ec27162_8072_1_688 (ec27162_8072_1_3249 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3263 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1647 (nat_lit 1)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2919 A D κ H c B S (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3221224979734946254848)) (ec27162_8072_1_3256 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3264 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_8072_1_276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1647 (nat_lit 1)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2918 A D κ H c B S (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3221224979734946254848)) (ec27162_8072_1_3256 A D κ H c B S)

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

@[reducible] noncomputable def ec74239_1547_1_303 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1547_1_295

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


