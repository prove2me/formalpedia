-- Prove2me | Definitions.hex_4c.hex_c8.Def_OAIQ844VE155
-- name    : OAIQ844VE155
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:49:57.173666+00:00
-- url     : https://prove2.me/theorems/4cc83300-ff84-589a-91ee-e663e8e56ead
-- title:
--   Definitions bundle OAIQ844VE155 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 47 declarations of OpenAI's Lean: 4 definitions and 43 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.pull`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_174`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_176`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE132`, `OAIQ844VE133`, `OAIQ844VE135`, `OAIQ844VE136` and `OAIQ844VE137` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE173`, `OAIQ844VE174`, `OAIQ844VE175`, `OAIQ844VE176`, `OAIQ844VE177` and `OAIQ844VE178`.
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
import Definitions.hex_d2.hex_21.Def_OAIQ844VE132
import Definitions.hex_73.hex_78.Def_OAIQ844VE133
import Definitions.hex_cb.hex_cf.Def_OAIQ844VE135
import Definitions.hex_b4.hex_89.Def_OAIQ844VE136
import Definitions.hex_1a.hex_7f.Def_OAIQ844VE137

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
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

local notation "R" => WP (Option a.ι) a.s (ZMod p)
local notation "S" => WP a.Axis a.s (ZMod p)

/-! ## Digit substitution -/

def pull : R →ₐ[ZMod p] S :=
  waeval (fun i => expandW (a.input p i))

/-! ## Degree and energy bounds -/

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

namespace Setup

include g

omit g in
theorem ec27162_3608_1_395 :
    ∀ (A B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_3608_1_255 A B) (Nat.add ec27162_3608_1_195 ec27162_3608_1_232) (Bool.or Bool.false Bool.false) :=
  fun (A B : Real) ↦ ec27162_3608_1_366 A B (ec27162_3608_1_318 A B)

omit g in
theorem ec27162_4222_1_1336 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (ec27162_4222_1_765 A D κ H c S) (ec27162_4222_1_1301 A D κ H c S))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast.{0} Real Real.instNatCast (ec27162_4222_1_765 A D κ H c S)) (@Nat.cast.{0} Real Real.instNatCast (ec27162_4222_1_1301 A D κ H c S))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec27162_4222_1_765 A D κ H c S) (ec27162_4222_1_1301 A D κ H c S)

omit g in
theorem ec27162_4222_1_1354 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (ec27162_4222_1_398 A D κ H c S) (ec27162_4222_1_1340 A D κ H c S))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast.{0} Real Real.instNatCast (ec27162_4222_1_398 A D κ H c S)) (@Nat.cast.{0} Real Real.instNatCast (ec27162_4222_1_1340 A D κ H c S))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec27162_4222_1_398 A D κ H c S) (ec27162_4222_1_1340 A D κ H c S)

omit g in
theorem ec27162_4222_1_1358 :
    ∀ (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_4222_1_136 (ec27162_4222_1_732 A)) ec27162_4222_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_136 (nat_lit 1)) :=
  fun (A : Real) ↦ ec27162_4222_1_862 A (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec27162_4222_1_1314 A)

omit g in
theorem ec27162_4222_1_1372 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1844674407370955163200) ec27162_4222_1_434 (ec27162_4222_1_1355 A D κ H c B S) ec27162_4222_1_434 (ec27162_4222_1_1355 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1844674407370955163200) ec27162_4222_1_434 (ec27162_4222_1_1355 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1374 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1369 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1369 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_4222_1_1369 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1375 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1369 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1369 A D κ H c B S) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1369 A D κ H c B S) (Nat.add k l) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_4222_1_1369 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1376 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1369 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1369 A D κ H c B S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_4222_1_1369 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1377 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1369 A D κ H c B S) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1369 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_4222_1_1369 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1406 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516694630420) ec27162_4222_1_121 (ec27162_4222_1_1008 A D κ H c B S) ec27162_4222_1_3 ec27162_4222_1_296 :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1066 A D κ H c B S ec27162_4222_1_3 (ec27162_4222_1_809 A D κ H c S) ec27162_4222_1_296 (ec27162_4222_1_1326 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1411 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec27162_4222_1_229 ec27162_4222_1_805) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_4222_1_102) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_229 (nat_lit 1)) :=
  ec27162_4222_1_907 (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec27162_4222_1_1384

omit g in
theorem ec27162_4222_1_1418 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294901762865477119900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294901762865477119900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_521 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S)

omit g in
theorem ec27162_4222_1_1428 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1425 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1425 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_4222_1_1425 A D κ H c S)

omit g in
theorem ec27162_4222_1_1429 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1425 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1425 A D κ H c S) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add k l) Bool.true :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_4222_1_1425 A D κ H c S)

omit g in
theorem ec27162_4222_1_1434 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1425 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1425 A D κ H c S) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add k l) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_4222_1_1425 A D κ H c S)

omit g in
theorem ec27162_4222_1_1435 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_4222_1_1425 A D κ H c S)

omit g in
theorem ec27162_4222_1_1437 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_4222_1_1420 A D κ H c S)

omit g in
theorem ec27162_4222_1_1440 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1425 A D κ H c S) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1425 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_4222_1_1425 A D κ H c S)

omit g in
theorem ec27162_4222_1_1442 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1425 A D κ H c S) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1425 A D κ H c S) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1425 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_4222_1_1425 A D κ H c S)

omit g in
theorem ec27162_4222_1_1448 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1425 A D κ H c S) ec27162_4222_1_102 ec27162_4222_1_557 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1425 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_4222_1_102) (Nat.mul n ec27162_4222_1_557) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1440 A D κ H c S ec27162_4222_1_102 ec27162_4222_1_557

omit g in
theorem ec27162_4222_1_1485 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1480 A D κ H c B S) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1480 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_4222_1_1480 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1488 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1480 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1480 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_4222_1_1480 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1496 :
    ∀ (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_851 A) (Nat.add ec27162_4222_1_474 ec27162_4222_1_356) Bool.false :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_4222_1_851 A) (ec27162_4222_1_227 A) (ec27162_4222_1_409 A) ec27162_4222_1_474 ec27162_4222_1_356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_4222_1_851 A) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_102 ec27162_4222_1_317 ec27162_4222_1_251 (ec27162_4222_1_844 A ec27162_4222_1_17 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_324 (ec27162_4222_1_1238 A)) (ec27162_4222_1_844 A (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec27162_4222_1_1314 A))) (ec27162_4222_1_862 A ec27162_4222_1_66 (ec27162_4222_1_409 A) (ec27162_4222_1_442 A) (ec27162_4222_1_856 A)) (ec27162_4222_1_246 A)

omit g in
theorem ec27162_4222_1_1533 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1534 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31691265003861060642072639897600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31691265003861060642072639897600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_664 d) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1536 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31691265003861060642072639897600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31691265003861060642072639897600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_664 d) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1537 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31691265003861060642072639897600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31691265003861060642072639897600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S) d t :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1538 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add k l) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_4222_1_1535 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1539 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_4222_1_1535 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1540 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add k l) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_4222_1_1535 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1541 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_4222_1_1535 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1542 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add k l) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_4222_1_1535 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1543 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add k l) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_4222_1_1535 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1544 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_4222_1_1535 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1545 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_4222_1_1535 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1546 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_4222_1_1535 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1547 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) ec27162_4222_1_102 ec27162_4222_1_684 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_4222_1_102) (Nat.mul n ec27162_4222_1_684) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1545 A D κ H c B S ec27162_4222_1_102 ec27162_4222_1_684

omit g in
theorem ec27162_4222_1_1548 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_672 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec27162_4222_1_91 ec27162_4222_1_876 (Nat.add ec27162_4222_1_336 ec27162_4222_1_458) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_672 (nat_lit 0) (ec27162_4222_1_114 ec27162_4222_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec27162_4222_1_942) (ec27162_4222_1_944 ec27162_4222_1_24 ec27162_4222_1_672 ec27162_4222_1_304 ec27162_4222_1_943) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_4222_1_942 ec27162_4222_1_336 ec27162_4222_1_458 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_4222_1_942 ec27162_4222_1_203 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_4222_1_942 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_102 (nat_lit 0) ec27162_4222_1_155 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec27162_4222_1_942) (ec27162_4222_1_949 (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec27162_4222_1_1280) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_4222_1_942 ec27162_4222_1_193 ec27162_4222_1_672 ec27162_4222_1_239 ec27162_4222_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_4222_1_942 ec27162_4222_1_102 ec27162_4222_1_131 (nat_lit 10000000000) (ec27162_4222_1_944 (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec27162_4222_1_1280)) (ec27162_4222_1_949 ec27162_4222_1_24 ec27162_4222_1_672 ec27162_4222_1_304 ec27162_4222_1_943) ec27162_4222_1_1052))

omit g in
theorem ec27162_4222_1_1550 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero A :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_672 A ec27162_4222_1_1548 (ec27162_4222_1_216 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_1551 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero A (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_1550 A D κ H c B K g) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut_ge A)

omit g in
theorem ec27162_4222_1_1589 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_409 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_409 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec27162_4222_1_409 A)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_4222_1_409 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec27162_4222_1_136 (ec27162_4222_1_732 A) (Nat.add ec27162_4222_1_386 ec27162_4222_1_820) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_4222_1_409 A) (nat_lit 0) ec27162_4222_1_375 (ec27162_4222_1_864 A) (ec27162_4222_1_1236 A) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec27162_4222_1_867 A ec27162_4222_1_386 ec27162_4222_1_820 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_4222_1_851 A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (nat_lit 0) ec27162_4222_1_288 (ec27162_4222_1_865 A) (ec27162_4222_1_1313 A) (ec27162_4222_1_1551 A D κ H c B K g)) (ec27162_4222_1_867 A ec27162_4222_1_315 ec27162_4222_1_659 Bool.false Bool.false (ec27162_4222_1_866 A OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_102 (nat_lit 0) ec27162_4222_1_255 (ec27162_4222_1_865 A) (ec27162_4222_1_1358 A) ec27162_4222_1_241) (ec27162_4222_1_1496 A)))))

omit g in
theorem ec27162_4222_1_1637 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_4222_1_901 (Nat.add ec27162_4222_1_652 ec27162_4222_1_1110) (Bool.or Bool.true Bool.true) :=
  ec27162_4222_1_915 ec27162_4222_1_652 ec27162_4222_1_1110 Bool.true Bool.true (ec27162_4222_1_913 ec27162_4222_1_619 Bool.true (nat_lit 12799) (ec27162_4222_1_910 ec27162_4222_1_174 ec27162_4222_1_107 ec27162_4222_1_361 ec27162_4222_1_438 (ec27162_4222_1_1029 (nat_lit 69) ec27162_4222_1_1411) (ec27162_4222_1_914 ec27162_4222_1_59 ec27162_4222_1_401 (nat_lit 100) (ec27162_4222_1_899 ec27162_4222_1_71 ec27162_4222_1_59 ec27162_4222_1_465 ec27162_4222_1_1248)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec27162_4222_1_158 ec27162_4222_1_838 (Nat.add ec27162_4222_1_530 ec27162_4222_1_570) ec27162_4222_1_174 ec27162_4222_1_107 (Nat.mul (nat_lit 69) ec27162_4222_1_207) (Nat.mul (nat_lit 100) ec27162_4222_1_373) (ec27162_4222_1_937 ec27162_4222_1_102 ec27162_4222_1_207 (nat_lit 69) (ec27162_4222_1_923 (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec27162_4222_1_1350)) (ec27162_4222_1_935 ec27162_4222_1_59 ec27162_4222_1_373 (nat_lit 100) (ec27162_4222_1_922 ec27162_4222_1_81 ec27162_4222_1_59 ec27162_4222_1_695 ec27162_4222_1_926)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_4222_1_924 ec27162_4222_1_530 ec27162_4222_1_570 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_4222_1_924 ec27162_4222_1_174 ec27162_4222_1_505 ec27162_4222_1_291 ec27162_4222_1_381 (ec27162_4222_1_935 ec27162_4222_1_102 ec27162_4222_1_247 (nat_lit 69) (ec27162_4222_1_922 (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec27162_4222_1_1350)) (ec27162_4222_1_937 ec27162_4222_1_475 ec27162_4222_1_272 (nat_lit 100) (ec27162_4222_1_923 ec27162_4222_1_36 ec27162_4222_1_475 ec27162_4222_1_332 ec27162_4222_1_1256)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_4222_1_924 ec27162_4222_1_535 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_4222_1_924 ec27162_4222_1_475 ec27162_4222_1_59 ec27162_4222_1_266 ec27162_4222_1_372 (ec27162_4222_1_922 ec27162_4222_1_36 ec27162_4222_1_475 ec27162_4222_1_332 ec27162_4222_1_1256) (ec27162_4222_1_923 ec27162_4222_1_81 ec27162_4222_1_59 ec27162_4222_1_695 ec27162_4222_1_926) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec27162_4222_1_915 ec27162_4222_1_673 ec27162_4222_1_875 Bool.true Bool.false (ec27162_4222_1_913 ec27162_4222_1_632 Bool.true (nat_lit 99) (ec27162_4222_1_910 ec27162_4222_1_168 ec27162_4222_1_106 ec27162_4222_1_364 ec27162_4222_1_462 (ec27162_4222_1_1029 (nat_lit 20493) ec27162_4222_1_1411) (ec27162_4222_1_914 ec27162_4222_1_61 ec27162_4222_1_420 (nat_lit 1280) (ec27162_4222_1_899 ec27162_4222_1_159 ec27162_4222_1_61 ec27162_4222_1_610 ec27162_4222_1_902)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1382920) ec27162_4222_1_142 ec27162_4222_1_615 (Nat.add ec27162_4222_1_601 ec27162_4222_1_599) ec27162_4222_1_168 ec27162_4222_1_106 (Nat.mul (nat_lit 20493) ec27162_4222_1_208) (Nat.mul (nat_lit 1280) ec27162_4222_1_334) (ec27162_4222_1_752 ec27162_4222_1_102 ec27162_4222_1_208 (nat_lit 20493) (ec27162_4222_1_738 (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec27162_4222_1_1277)) (ec27162_4222_1_759 ec27162_4222_1_61 ec27162_4222_1_334 (nat_lit 1280) (ec27162_4222_1_735 ec27162_4222_1_44 ec27162_4222_1_61 ec27162_4222_1_299 ec27162_4222_1_1169)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_4222_1_734 ec27162_4222_1_601 ec27162_4222_1_599 Bool.true Bool.false (ec27162_4222_1_760 ec27162_4222_1_564 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_4222_1_734 ec27162_4222_1_168 ec27162_4222_1_112 ec27162_4222_1_285 ec27162_4222_1_402 (ec27162_4222_1_759 ec27162_4222_1_102 ec27162_4222_1_200 (nat_lit 20493) (ec27162_4222_1_735 (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec27162_4222_1_1277)) (ec27162_4222_1_752 ec27162_4222_1_57 ec27162_4222_1_367 (nat_lit 12800) (ec27162_4222_1_738 ec27162_4222_1_80 ec27162_4222_1_57 ec27162_4222_1_467 ec27162_4222_1_737)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec27162_4222_1_144 ec27162_4222_1_839 (Nat.add ec27162_4222_1_571 ec27162_4222_1_631) ec27162_4222_1_168 ec27162_4222_1_112 (Nat.mul (nat_lit 20493) ec27162_4222_1_242) (Nat.mul (nat_lit 12800) ec27162_4222_1_344) (ec27162_4222_1_939 ec27162_4222_1_102 ec27162_4222_1_242 (nat_lit 20493) (ec27162_4222_1_931 (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec27162_4222_1_1349)) (ec27162_4222_1_936 ec27162_4222_1_57 ec27162_4222_1_344 (nat_lit 12800) (ec27162_4222_1_919 ec27162_4222_1_64 ec27162_4222_1_57 ec27162_4222_1_685 ec27162_4222_1_916)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_4222_1_927 ec27162_4222_1_571 ec27162_4222_1_631 Bool.true Bool.false (ec27162_4222_1_934 ec27162_4222_1_536 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_4222_1_927 ec27162_4222_1_174 ec27162_4222_1_505 ec27162_4222_1_322 ec27162_4222_1_359 (ec27162_4222_1_936 ec27162_4222_1_102 ec27162_4222_1_199 (nat_lit 69) (ec27162_4222_1_919 (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec27162_4222_1_1349)) (ec27162_4222_1_939 ec27162_4222_1_475 ec27162_4222_1_326 (nat_lit 100) (ec27162_4222_1_931 ec27162_4222_1_16 ec27162_4222_1_475 ec27162_4222_1_276 ec27162_4222_1_1260)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec27162_4222_1_934 ec27162_4222_1_591 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec27162_4222_1_927 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec27162_4222_1_475) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec27162_4222_1_57) ec27162_4222_1_348 ec27162_4222_1_395 (ec27162_4222_1_936 ec27162_4222_1_475 ec27162_4222_1_271 (nat_lit 594) (ec27162_4222_1_919 ec27162_4222_1_16 ec27162_4222_1_475 ec27162_4222_1_276 ec27162_4222_1_1260)) (ec27162_4222_1_939 ec27162_4222_1_57 ec27162_4222_1_350 (nat_lit 256) (ec27162_4222_1_931 ec27162_4222_1_64 ec27162_4222_1_57 ec27162_4222_1_685 ec27162_4222_1_916)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)))))) (ec27162_4222_1_760 ec27162_4222_1_551 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_4222_1_734 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec27162_4222_1_57) ec27162_4222_1_61 ec27162_4222_1_406 ec27162_4222_1_319 (ec27162_4222_1_759 ec27162_4222_1_57 ec27162_4222_1_354 (nat_lit 10) (ec27162_4222_1_735 ec27162_4222_1_80 ec27162_4222_1_57 ec27162_4222_1_467 ec27162_4222_1_737)) (ec27162_4222_1_738 ec27162_4222_1_44 ec27162_4222_1_61 ec27162_4222_1_299 ec27162_4222_1_1169) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))))))) (ec27162_4222_1_913 ec27162_4222_1_843 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_4222_1_901 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27162_4222_1_115 ec27162_4222_1_61) ec27162_4222_1_58 ec27162_4222_1_662 ec27162_4222_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec27162_4222_1_901 ec27162_4222_1_115 ec27162_4222_1_61 ec27162_4222_1_430 ec27162_4222_1_432 (ec27162_4222_1_911 ec27162_4222_1_59 ec27162_4222_1_413 (nat_lit 10) (ec27162_4222_1_907 ec27162_4222_1_71 ec27162_4222_1_59 ec27162_4222_1_465 ec27162_4222_1_1248)) (ec27162_4222_1_907 ec27162_4222_1_159 ec27162_4222_1_61 ec27162_4222_1_610 ec27162_4222_1_902)) (ec27162_4222_1_899 ec27162_4222_1_32 ec27162_4222_1_58 ec27162_4222_1_301 ec27162_4222_1_1339) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))))

omit g in
theorem ec27162_4222_1_1665 :
    @LT.lt.{0} Real Real.instLT ec27162_4222_1_180 ec27162_4222_1_97 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 17874000) ec27162_4222_1_229 ec27162_4222_1_805 (Nat.add ec27162_4222_1_652 ec27162_4222_1_1110) ec27162_4222_1_180 ec27162_4222_1_97 (Nat.mul (nat_lit 5865) ec27162_4222_1_265) (Nat.mul (nat_lit 256) ec27162_4222_1_389) (ec27162_4222_1_914 ec27162_4222_1_102 ec27162_4222_1_265 (nat_lit 5865) (ec27162_4222_1_899 (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec27162_4222_1_1384)) (ec27162_4222_1_911 ec27162_4222_1_58 ec27162_4222_1_389 (nat_lit 256) (ec27162_4222_1_907 ec27162_4222_1_32 ec27162_4222_1_58 ec27162_4222_1_301 ec27162_4222_1_1339)) (nat_lit 499) (@Eq.refl.{1} Bool Bool.true) ec27162_4222_1_1637

end Setup

/-! ## Target -/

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

@[reducible] noncomputable def ec74239_1292_1_135 :
    Nat :=
  ec74239_1292_1_0 ec74239_1292_1_130

@[reducible] noncomputable def ec74239_1292_1_174 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614078674587999085190971392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614078674587999085190971392) ec74239_1292_1_54) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614078674587999085190971392) ec74239_1292_1_54 (ec74239_1292_1_36 P) (ec74239_1292_1_155 P)

@[reducible] noncomputable def ec74239_1292_1_176 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec74239_1292_1_38) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec74239_1292_1_38 (ec74239_1292_1_125 P) (ec74239_1292_1_141 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


