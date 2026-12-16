-- Prove2me | Definitions.hex_2b.hex_0d.Def_OAIQ844VE196
-- name    : OAIQ844VE196
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:12:59.052702+00:00
-- url     : https://prove2.me/theorems/2b0d1f6a-4a57-5be9-9375-f1446c29eac9
-- title:
--   Definitions bundle OAIQ844VE196 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 264 declarations of OpenAI's Lean: 253 definitions and 11 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_101`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_4`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1011`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1023`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1027`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1028`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1030`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1032`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1035`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1047`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1049`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1054`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1057`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1062`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1073`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1076`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1077`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1079`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1080`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1085`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1106`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1109`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1110`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1128`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1133`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1135`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1139`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1152`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1160`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1163`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1164`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1165`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1177`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1183`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1185`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1188`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1190`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1204`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1212` and 213 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE172`, `OAIQ844VE173`, `OAIQ844VE174`, `OAIQ844VE175`, `OAIQ844VE177` and `OAIQ844VE178` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE208`, `OAIQ844VE210`, `OAIQ844VE211` and `OAIQ844VE212`.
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
import Definitions.hex_46.hex_e2.Def_OAIQ844VE172
import Definitions.hex_49.hex_a7.Def_OAIQ844VE173
import Definitions.hex_92.hex_91.Def_OAIQ844VE174
import Definitions.hex_64.hex_e6.Def_OAIQ844VE175
import Definitions.hex_28.hex_52.Def_OAIQ844VE177
import Definitions.hex_c3.hex_3b.Def_OAIQ844VE178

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
@[reducible] noncomputable def ec73929_3569_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49360) (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_101 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Nat → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real) → Prod.{0, 0} (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (Fin (ec73929_3569_1_23 B K H a)) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @OAI.NumberTheory.ABC.Witt.scaledWt.{0} (ec73929_3569_1_23 B K H a) (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) p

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
theorem ec27162_7006_1_221 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec27162_7006_1_108) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec27162_7006_1_108 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec27162_7006_1_108 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 44) ec27162_7006_1_108 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec27162_7006_1_108 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec27162_7006_1_108

omit g in
theorem ec27162_7006_1_228 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec27162_7006_1_131), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 s ec27162_7006_1_131 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec27162_7006_1_131

omit g in
theorem ec27162_7006_1_231 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec27162_7006_1_108) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec27162_7006_1_108 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec27162_7006_1_108 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec27162_7006_1_108

omit g in
theorem ec27162_7006_1_235 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec27162_7006_1_108) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec27162_7006_1_108 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec27162_7006_1_108 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_108 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec27162_7006_1_108

omit g in
theorem ec27162_7006_1_244 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec27162_7006_1_108), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec27162_7006_1_108 s ec27162_7006_1_108 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec27162_7006_1_108

omit g in
theorem ec27162_7006_1_248 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec27162_7006_1_108) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec27162_7006_1_108 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec27162_7006_1_108 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_108 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec27162_7006_1_108

omit g in
theorem ec27162_7006_1_302 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec27162_7006_1_223) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_223 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec27162_7006_1_223

omit g in
@[reducible] noncomputable def ec27162_7006_1_326 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 67921920) ec27162_7006_1_204

omit g in
@[reducible] noncomputable def ec27162_7006_1_327 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec27162_7006_1_216

omit g in
theorem ec27162_7006_1_330 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec27162_7006_1_223) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec27162_7006_1_223

omit g in
@[reducible] noncomputable def ec27162_7006_1_334 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_222

omit g in
@[reducible] noncomputable def ec27162_7006_1_336 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_234

omit g in
@[reducible] noncomputable def ec27162_7006_1_344 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_239

omit g in
@[reducible] noncomputable def ec27162_7006_1_350 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 265320) ec27162_7006_1_201

omit g in
@[reducible] noncomputable def ec27162_7006_1_362 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2800) ec27162_7006_1_237

omit g in
@[reducible] noncomputable def ec27162_7006_1_372 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 582760) ec27162_7006_1_207

omit g in
theorem ec27162_7006_1_377 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec27162_7006_1_223) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_223 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec27162_7006_1_223

omit g in
theorem ec27162_7006_1_381 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec27162_7006_1_223) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec27162_7006_1_223 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec27162_7006_1_223

omit g in
theorem ec27162_7006_1_382 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec27162_7006_1_223), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 s ec27162_7006_1_223 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec27162_7006_1_223

omit g in
@[reducible] noncomputable def ec27162_7006_1_428 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_303

omit g in
@[reducible] noncomputable def ec27162_7006_1_433 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_336

omit g in
@[reducible] noncomputable def ec27162_7006_1_437 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_344

omit g in
@[reducible] noncomputable def ec27162_7006_1_450 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec27162_7006_1_327

omit g in
@[reducible] noncomputable def ec27162_7006_1_471 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2800) ec27162_7006_1_362

omit g in
@[reducible] noncomputable def ec27162_7006_1_476 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_334

omit g in
@[reducible] noncomputable def ec27162_7006_1_494 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec27162_7006_1_307

omit g in
@[reducible] noncomputable def ec27162_7006_1_526 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2800) ec27162_7006_1_471

omit g in
@[reducible] noncomputable def ec27162_7006_1_527 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec27162_7006_1_450

omit g in
@[reducible] noncomputable def ec27162_7006_1_531 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_433

omit g in
@[reducible] noncomputable def ec27162_7006_1_548 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec27162_7006_1_494

omit g in
@[reducible] noncomputable def ec27162_7006_1_563 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_476

omit g in
@[reducible] noncomputable def ec27162_7006_1_586 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_428

omit g in
@[reducible] noncomputable def ec27162_7006_1_587 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_437

omit g in
@[reducible] noncomputable def ec27162_7006_1_604 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_563

omit g in
@[reducible] noncomputable def ec27162_7006_1_606 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec27162_7006_1_527

omit g in
@[reducible] noncomputable def ec27162_7006_1_609 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2800) ec27162_7006_1_526

omit g in
@[reducible] noncomputable def ec27162_7006_1_618 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_531

omit g in
@[reducible] noncomputable def ec27162_7006_1_620 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_587

omit g in
@[reducible] noncomputable def ec27162_7006_1_629 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec27162_7006_1_548

omit g in
@[reducible] noncomputable def ec27162_7006_1_634 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_586

omit g in
@[reducible] noncomputable def ec27162_7006_1_640 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_629

omit g in
@[reducible] noncomputable def ec27162_7006_1_642 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_629

omit g in
@[reducible] noncomputable def ec27162_7006_1_658 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_618

omit g in
@[reducible] noncomputable def ec27162_7006_1_661 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec27162_7006_1_606

omit g in
@[reducible] noncomputable def ec27162_7006_1_663 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_620

omit g in
@[reducible] noncomputable def ec27162_7006_1_669 :
    Nat :=
  ec27162_7006_1_642 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_671 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_634

omit g in
@[reducible] noncomputable def ec27162_7006_1_675 :
    Nat :=
  ec27162_7006_1_640 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_681 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_604

omit g in
@[reducible] noncomputable def ec27162_7006_1_696 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_671

omit g in
@[reducible] noncomputable def ec27162_7006_1_700 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_658

omit g in
@[reducible] noncomputable def ec27162_7006_1_707 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec27162_7006_1_661

omit g in
@[reducible] noncomputable def ec27162_7006_1_709 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_681

omit g in
@[reducible] noncomputable def ec27162_7006_1_710 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_663

omit g in
@[reducible] noncomputable def ec27162_7006_1_716 :
    Nat :=
  ec27162_7006_1_640 ec27162_7006_1_51

omit g in
@[reducible] noncomputable def ec27162_7006_1_733 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_709

omit g in
@[reducible] noncomputable def ec27162_7006_1_737 :
    Nat :=
  ec27162_7006_1_642 ec27162_7006_1_107

omit g in
@[reducible] noncomputable def ec27162_7006_1_738 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_696

omit g in
@[reducible] noncomputable def ec27162_7006_1_749 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_710

omit g in
@[reducible] noncomputable def ec27162_7006_1_751 :
    Nat :=
  ec27162_7006_1_640 ec27162_7006_1_107

omit g in
@[reducible] noncomputable def ec27162_7006_1_752 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_700

omit g in
@[reducible] noncomputable def ec27162_7006_1_760 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_7006_1_751

omit g in
@[reducible] noncomputable def ec27162_7006_1_768 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_752

omit g in
@[reducible] noncomputable def ec27162_7006_1_769 :
    Nat :=
  ec27162_7006_1_642 ec27162_7006_1_253

omit g in
@[reducible] noncomputable def ec27162_7006_1_772 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_749

omit g in
@[reducible] noncomputable def ec27162_7006_1_777 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_733

omit g in
@[reducible] noncomputable def ec27162_7006_1_778 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_738

omit g in
@[reducible] noncomputable def ec27162_7006_1_787 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_778

omit g in
@[reducible] noncomputable def ec27162_7006_1_793 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_768

omit g in
@[reducible] noncomputable def ec27162_7006_1_794 :
    Nat :=
  ec27162_7006_1_640 ec27162_7006_1_307

omit g in
@[reducible] noncomputable def ec27162_7006_1_797 :
    Nat :=
  ec27162_7006_1_642 ec27162_7006_1_307

omit g in
@[reducible] noncomputable def ec27162_7006_1_805 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_777

omit g in
@[reducible] noncomputable def ec27162_7006_1_807 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_772

omit g in
@[reducible] noncomputable def ec27162_7006_1_823 :
    Nat :=
  ec27162_7006_1_640 ec27162_7006_1_494

omit g in
@[reducible] noncomputable def ec27162_7006_1_824 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_793

omit g in
@[reducible] noncomputable def ec27162_7006_1_825 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_787

omit g in
@[reducible] noncomputable def ec27162_7006_1_827 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_805

omit g in
@[reducible] noncomputable def ec27162_7006_1_829 :
    Nat :=
  ec27162_7006_1_642 ec27162_7006_1_494

omit g in
@[reducible] noncomputable def ec27162_7006_1_834 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_807

omit g in
@[reducible] noncomputable def ec27162_7006_1_845 :
    Nat :=
  ec27162_7006_1_642 ec27162_7006_1_548

omit g in
@[reducible] noncomputable def ec27162_7006_1_846 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_834

omit g in
@[reducible] noncomputable def ec27162_7006_1_851 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_824

omit g in
@[reducible] noncomputable def ec27162_7006_1_855 :
    Nat :=
  ec27162_7006_1_640 ec27162_7006_1_548

omit g in
@[reducible] noncomputable def ec27162_7006_1_864 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_825

omit g in
@[reducible] noncomputable def ec27162_7006_1_867 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_827

omit g in
@[reducible] noncomputable def ec27162_7006_1_884 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_851

omit g in
@[reducible] noncomputable def ec27162_7006_1_885 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_846

omit g in
@[reducible] noncomputable def ec27162_7006_1_887 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_864

omit g in
@[reducible] noncomputable def ec27162_7006_1_890 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) ec27162_7006_1_867

omit g in
@[reducible] noncomputable def ec27162_7006_1_896 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_887

omit g in
@[reducible] noncomputable def ec27162_7006_1_903 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_887

omit g in
@[reducible] noncomputable def ec27162_7006_1_909 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_885

omit g in
@[reducible] noncomputable def ec27162_7006_1_911 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_884

omit g in
@[reducible] noncomputable def ec27162_7006_1_914 :
    Nat :=
  ec27162_7006_1_896 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_915 :
    Nat :=
  ec27162_7006_1_903 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_929 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_909

omit g in
@[reducible] noncomputable def ec27162_7006_1_930 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_909

omit g in
@[reducible] noncomputable def ec27162_7006_1_932 :
    Nat :=
  ec27162_7006_1_903 ec27162_7006_1_55

omit g in
@[reducible] noncomputable def ec27162_7006_1_934 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1051716) ec27162_7006_1_911

omit g in
@[reducible] noncomputable def ec27162_7006_1_941 :
    Nat :=
  ec27162_7006_1_930 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_947 :
    Nat :=
  ec27162_7006_1_896 ec27162_7006_1_55

omit g in
@[reducible] noncomputable def ec27162_7006_1_948 :
    Nat :=
  ec27162_7006_1_929 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_7006_1_954 :
    Nat :=
  ec27162_7006_1_929 ec27162_7006_1_19

omit g in
@[reducible] noncomputable def ec27162_7006_1_956 :
    Nat :=
  ec27162_7006_1_896 ec27162_7006_1_150

omit g in
@[reducible] noncomputable def ec27162_7006_1_957 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_7006_1_941

omit g in
@[reducible] noncomputable def ec27162_7006_1_962 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec27162_7006_1_941

omit g in
@[reducible] noncomputable def ec27162_7006_1_968 :
    Nat :=
  ec27162_7006_1_930 ec27162_7006_1_19

omit g in
@[reducible] noncomputable def ec27162_7006_1_970 :
    Nat :=
  ec27162_7006_1_903 ec27162_7006_1_150

omit g in
@[reducible] noncomputable def ec27162_7006_1_982 :
    Nat :=
  ec27162_7006_1_896 ec27162_7006_1_232

omit g in
@[reducible] noncomputable def ec27162_7006_1_986 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_7006_1_968

omit g in
@[reducible] noncomputable def ec27162_7006_1_989 :
    Nat :=
  ec27162_7006_1_903 ec27162_7006_1_232

omit g in
@[reducible] noncomputable def ec27162_7006_1_990 :
    Nat :=
  ec27162_7006_1_930 ec27162_7006_1_124

omit g in
@[reducible] noncomputable def ec27162_7006_1_993 :
    Nat :=
  ec27162_7006_1_929 ec27162_7006_1_124

omit g in
@[reducible] noncomputable def ec27162_7006_1_1011 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 10146805)) ec27162_7006_1_957

omit g in
@[reducible] noncomputable def ec27162_7006_1_1023 :
    Nat :=
  Nat.mul (nat_lit 594) ec27162_7006_1_993

omit g in
@[reducible] noncomputable def ec27162_7006_1_1027 :
    Nat :=
  ec27162_7006_1_929 ec27162_7006_1_239

omit g in
@[reducible] noncomputable def ec27162_7006_1_1028 :
    Nat :=
  Nat.add ec27162_7006_1_769 ec27162_7006_1_675

omit g in
@[reducible] noncomputable def ec27162_7006_1_1030 :
    Nat :=
  ec27162_7006_1_903 ec27162_7006_1_303

omit g in
@[reducible] noncomputable def ec27162_7006_1_1032 :
    Nat :=
  ec27162_7006_1_896 ec27162_7006_1_303

omit g in
@[reducible] noncomputable def ec27162_7006_1_1035 :
    Nat :=
  ec27162_7006_1_930 ec27162_7006_1_239

omit g in
@[reducible] noncomputable def ec27162_7006_1_1047 :
    Nat :=
  ec27162_7006_1_41 ec27162_7006_1_986

omit g in
@[reducible] noncomputable def ec27162_7006_1_1049 :
    Nat :=
  ec27162_7006_1_903 ec27162_7006_1_428

omit g in
@[reducible] noncomputable def ec27162_7006_1_1054 :
    Nat :=
  ec27162_7006_1_929 ec27162_7006_1_344

omit g in
@[reducible] noncomputable def ec27162_7006_1_1057 :
    Nat :=
  ec27162_7006_1_896 ec27162_7006_1_428

omit g in
@[reducible] noncomputable def ec27162_7006_1_1062 :
    Nat :=
  ec27162_7006_1_930 ec27162_7006_1_344

omit g in
@[reducible] noncomputable def ec27162_7006_1_1073 :
    Nat :=
  ec27162_7006_1_930 ec27162_7006_1_437

omit g in
@[reducible] noncomputable def ec27162_7006_1_1076 :
    Nat :=
  ec27162_7006_1_929 ec27162_7006_1_437

omit g in
@[reducible] noncomputable def ec27162_7006_1_1077 :
    Nat :=
  Nat.add ec27162_7006_1_669 ec27162_7006_1_823

omit g in
@[reducible] noncomputable def ec27162_7006_1_1079 :
    Nat :=
  ec27162_7006_1_903 ec27162_7006_1_586

omit g in
@[reducible] noncomputable def ec27162_7006_1_1080 :
    Nat :=
  Nat.add ec27162_7006_1_797 ec27162_7006_1_716

omit g in
@[reducible] noncomputable def ec27162_7006_1_1085 :
    Nat :=
  ec27162_7006_1_896 ec27162_7006_1_586

omit g in
@[reducible] noncomputable def ec27162_7006_1_1105 :
    Nat :=
  ec27162_7006_1_930 ec27162_7006_1_587

omit g in
@[reducible] noncomputable def ec27162_7006_1_1106 :
    Nat :=
  ec27162_7006_1_929 ec27162_7006_1_587

omit g in
@[reducible] noncomputable def ec27162_7006_1_1109 :
    Nat :=
  ec27162_7006_1_896 ec27162_7006_1_634

omit g in
@[reducible] noncomputable def ec27162_7006_1_1110 :
    Nat :=
  ec27162_7006_1_903 ec27162_7006_1_634

omit g in
@[reducible] noncomputable def ec27162_7006_1_1128 :
    Nat :=
  ec27162_7006_1_896 ec27162_7006_1_671

omit g in
@[reducible] noncomputable def ec27162_7006_1_1133 :
    Nat :=
  ec27162_7006_1_903 ec27162_7006_1_671

omit g in
@[reducible] noncomputable def ec27162_7006_1_1135 :
    Nat :=
  ec27162_7006_1_929 ec27162_7006_1_620

omit g in
@[reducible] noncomputable def ec27162_7006_1_1139 :
    Nat :=
  ec27162_7006_1_930 ec27162_7006_1_620

omit g in
@[reducible] noncomputable def ec27162_7006_1_1152 :
    Nat :=
  Nat.add ec27162_7006_1_737 ec27162_7006_1_855

omit g in
@[reducible] noncomputable def ec27162_7006_1_1160 :
    Nat :=
  ec27162_7006_1_930 ec27162_7006_1_663

omit g in
@[reducible] noncomputable def ec27162_7006_1_1163 :
    Nat :=
  ec27162_7006_1_896 ec27162_7006_1_696

omit g in
@[reducible] noncomputable def ec27162_7006_1_1164 :
    Nat :=
  ec27162_7006_1_903 ec27162_7006_1_696

omit g in
@[reducible] noncomputable def ec27162_7006_1_1165 :
    Nat :=
  ec27162_7006_1_929 ec27162_7006_1_663

omit g in
@[reducible] noncomputable def ec27162_7006_1_1177 :
    Nat :=
  ec27162_7006_1_896 ec27162_7006_1_738

omit g in
@[reducible] noncomputable def ec27162_7006_1_1183 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_7006_1_1165

omit g in
@[reducible] noncomputable def ec27162_7006_1_1185 :
    Nat :=
  ec27162_7006_1_929 ec27162_7006_1_710

omit g in
@[reducible] noncomputable def ec27162_7006_1_1188 :
    Nat :=
  ec27162_7006_1_930 ec27162_7006_1_710

omit g in
@[reducible] noncomputable def ec27162_7006_1_1190 :
    Nat :=
  ec27162_7006_1_903 ec27162_7006_1_738

omit g in
@[reducible] noncomputable def ec27162_7006_1_1204 :
    Nat :=
  ec27162_7006_1_896 ec27162_7006_1_778

omit g in
@[reducible] noncomputable def ec27162_7006_1_1212 :
    Nat :=
  ec27162_7006_1_903 ec27162_7006_1_778

omit g in
@[reducible] noncomputable def ec27162_7006_1_1215 :
    Nat :=
  ec27162_7006_1_930 ec27162_7006_1_749

omit g in
@[reducible] noncomputable def ec27162_7006_1_1216 :
    Nat :=
  ec27162_7006_1_929 ec27162_7006_1_749

omit g in
@[reducible] noncomputable def ec27162_7006_1_1251 :
    Nat :=
  ec27162_7006_1_896 ec27162_7006_1_787

omit g in
@[reducible] noncomputable def ec27162_7006_1_1262 :
    Nat :=
  ec27162_7006_1_903 ec27162_7006_1_787

omit g in
@[reducible] noncomputable def ec27162_7006_1_1266 :
    Nat :=
  ec27162_7006_1_929 ec27162_7006_1_772

omit g in
@[reducible] noncomputable def ec27162_7006_1_1267 :
    Nat :=
  Nat.add ec27162_7006_1_829 ec27162_7006_1_845

omit g in
@[reducible] noncomputable def ec27162_7006_1_1269 :
    Nat :=
  ec27162_7006_1_930 ec27162_7006_1_772

omit g in
@[reducible] noncomputable def ec27162_7006_1_1287 :
    Nat :=
  ec27162_7006_1_896 ec27162_7006_1_825

omit g in
@[reducible] noncomputable def ec27162_7006_1_1290 :
    Nat :=
  ec27162_7006_1_929 ec27162_7006_1_807

omit g in
@[reducible] noncomputable def ec27162_7006_1_1291 :
    Nat :=
  ec27162_7006_1_930 ec27162_7006_1_807

omit g in
@[reducible] noncomputable def ec27162_7006_1_1298 :
    Nat :=
  ec27162_7006_1_903 ec27162_7006_1_825

omit g in
@[reducible] noncomputable def ec27162_7006_1_1300 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_7006_1_1266

omit g in
@[reducible] noncomputable def ec27162_7006_1_1314 :
    Nat :=
  ec27162_7006_1_903 ec27162_7006_1_864

omit g in
@[reducible] noncomputable def ec27162_7006_1_1321 :
    Nat :=
  ec27162_7006_1_929 ec27162_7006_1_834

omit g in
@[reducible] noncomputable def ec27162_7006_1_1322 :
    Nat :=
  ec27162_7006_1_896 ec27162_7006_1_864

omit g in
@[reducible] noncomputable def ec27162_7006_1_1323 :
    Nat :=
  ec27162_7006_1_930 ec27162_7006_1_834

omit g in
@[reducible] noncomputable def ec27162_7006_1_1326 :
    Nat :=
  ec27162_7006_1_930 ec27162_7006_1_846

omit g in
@[reducible] noncomputable def ec27162_7006_1_1330 :
    Nat :=
  ec27162_7006_1_929 ec27162_7006_1_846

omit g in
@[reducible] noncomputable def ec27162_7006_1_1334 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_7006_1_1321

omit g in
@[reducible] noncomputable def ec27162_7006_1_1354 :
    Nat :=
  ec27162_7006_1_930 ec27162_7006_1_885

omit g in
@[reducible] noncomputable def ec27162_7006_1_1355 :
    Nat :=
  ec27162_7006_1_929 ec27162_7006_1_885

omit g in
@[reducible] noncomputable def ec27162_7006_1_1357 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_7006_1_1354

omit g in
@[reducible] noncomputable def ec27162_7006_1_1362 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_7006_1_1355

omit g in
@[reducible] noncomputable def ec27162_7006_1_1396 :
    Nat :=
  Nat.add ec27162_7006_1_932 ec27162_7006_1_970

omit g in
@[reducible] noncomputable def ec27162_7006_1_1415 :
    Nat :=
  Nat.add ec27162_7006_1_948 ec27162_7006_1_990

omit g in
@[reducible] noncomputable def ec27162_7006_1_1435 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19583999)) ec27162_7006_1_1415

omit g in
@[reducible] noncomputable def ec27162_7006_1_1452 :
    Nat :=
  Nat.add ec27162_7006_1_1062 ec27162_7006_1_962

omit g in
@[reducible] noncomputable def ec27162_7006_1_1453 :
    Nat :=
  Nat.add ec27162_7006_1_1079 ec27162_7006_1_947

omit g in
@[reducible] noncomputable def ec27162_7006_1_1459 :
    Nat :=
  Nat.add ec27162_7006_1_1267 ec27162_7006_1_794

omit g in
@[reducible] noncomputable def ec27162_7006_1_1460 :
    Nat :=
  Nat.add ec27162_7006_1_915 ec27162_7006_1_1128

omit g in
@[reducible] noncomputable def ec27162_7006_1_1465 :
    Nat :=
  Nat.add ec27162_7006_1_1027 ec27162_7006_1_1062

omit g in
@[reducible] noncomputable def ec27162_7006_1_1468 :
    Nat :=
  Nat.add ec27162_7006_1_954 ec27162_7006_1_1105

omit g in
@[reducible] noncomputable def ec27162_7006_1_1474 :
    Nat :=
  ec27162_7006_1_41 ec27162_7006_1_1468

omit g in
@[reducible] noncomputable def ec27162_7006_1_1477 :
    Nat :=
  Nat.add ec27162_7006_1_1188 ec27162_7006_1_941

omit g in
@[reducible] noncomputable def ec27162_7006_1_1480 :
    Nat :=
  Nat.add ec27162_7006_1_1080 ec27162_7006_1_1077

omit g in
@[reducible] noncomputable def ec27162_7006_1_1481 :
    Nat :=
  Nat.add ec27162_7006_1_1110 ec27162_7006_1_1057

omit g in
@[reducible] noncomputable def ec27162_7006_1_1485 :
    Nat :=
  Nat.add ec27162_7006_1_1212 ec27162_7006_1_956

omit g in
@[reducible] noncomputable def ec27162_7006_1_1487 :
    Nat :=
  Nat.add ec27162_7006_1_989 ec27162_7006_1_1190

omit g in
@[reducible] noncomputable def ec27162_7006_1_1491 :
    Nat :=
  Nat.add ec27162_7006_1_1183 ec27162_7006_1_1035

omit g in
@[reducible] noncomputable def ec27162_7006_1_1492 :
    Nat :=
  Nat.add ec27162_7006_1_1032 ec27162_7006_1_1177

omit g in
@[reducible] noncomputable def ec27162_7006_1_1504 :
    Nat :=
  Nat.add ec27162_7006_1_1106 ec27162_7006_1_1135

omit g in
@[reducible] noncomputable def ec27162_7006_1_1524 :
    Nat :=
  Nat.add ec27162_7006_1_993 ec27162_7006_1_1323

omit g in
@[reducible] noncomputable def ec27162_7006_1_1528 :
    Nat :=
  Nat.add ec27162_7006_1_1133 ec27162_7006_1_1164

omit g in
@[reducible] noncomputable def ec27162_7006_1_1540 :
    Nat :=
  Nat.add ec27162_7006_1_1314 ec27162_7006_1_1030

omit g in
@[reducible] noncomputable def ec27162_7006_1_1544 :
    Nat :=
  Nat.add ec27162_7006_1_1076 ec27162_7006_1_1269

omit g in
@[reducible] noncomputable def ec27162_7006_1_1548 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5898239)) ec27162_7006_1_1524

omit g in
@[reducible] noncomputable def ec27162_7006_1_1553 :
    Nat :=
  Nat.add ec27162_7006_1_1185 ec27162_7006_1_1160

omit g in
@[reducible] noncomputable def ec27162_7006_1_1555 :
    Nat :=
  Nat.add ec27162_7006_1_1216 ec27162_7006_1_1139

omit g in
@[reducible] noncomputable def ec27162_7006_1_1559 :
    Nat :=
  ec27162_7006_1_41 ec27162_7006_1_1544

omit g in
@[reducible] noncomputable def ec27162_7006_1_1563 :
    Nat :=
  Nat.add ec27162_7006_1_1396 ec27162_7006_1_914

omit g in
@[reducible] noncomputable def ec27162_7006_1_1569 :
    Nat :=
  ec27162_7006_1_16 ec27162_7006_1_1553

omit g in
@[reducible] noncomputable def ec27162_7006_1_1570 :
    Nat :=
  ec27162_7006_1_41 ec27162_7006_1_1555

omit g in
@[reducible] noncomputable def ec27162_7006_1_1573 :
    Nat :=
  Nat.add ec27162_7006_1_1023 ec27162_7006_1_1357

omit g in
@[reducible] noncomputable def ec27162_7006_1_1576 :
    Nat :=
  Nat.add ec27162_7006_1_1251 ec27162_7006_1_1163

omit g in
@[reducible] noncomputable def ec27162_7006_1_1596 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 23039)) ec27162_7006_1_1573

omit g in
@[reducible] noncomputable def ec27162_7006_1_1606 :
    Nat :=
  Nat.add ec27162_7006_1_1290 ec27162_7006_1_1215

omit g in
@[reducible] noncomputable def ec27162_7006_1_1607 :
    Nat :=
  Nat.add ec27162_7006_1_760 ec27162_7006_1_1480

omit g in
@[reducible] noncomputable def ec27162_7006_1_1618 :
    Nat :=
  Nat.add ec27162_7006_1_1262 ec27162_7006_1_1298

omit g in
@[reducible] noncomputable def ec27162_7006_1_1620 :
    Nat :=
  ec27162_7006_1_41 ec27162_7006_1_1606

omit g in
@[reducible] noncomputable def ec27162_7006_1_1628 :
    Nat :=
  Nat.add ec27162_7006_1_1322 ec27162_7006_1_1287

omit g in
@[reducible] noncomputable def ec27162_7006_1_1631 :
    Nat :=
  Nat.add ec27162_7006_1_1047 ec27162_7006_1_1435

omit g in
@[reducible] noncomputable def ec27162_7006_1_1642 :
    Nat :=
  Nat.add ec27162_7006_1_1465 ec27162_7006_1_1011

omit g in
@[reducible] noncomputable def ec27162_7006_1_1656 :
    Nat :=
  Nat.add ec27162_7006_1_1334 ec27162_7006_1_1330

omit g in
@[reducible] noncomputable def ec27162_7006_1_1669 :
    Nat :=
  Nat.add ec27162_7006_1_1362 ec27162_7006_1_1326

omit g in
@[reducible] noncomputable def ec27162_7006_1_1672 :
    Nat :=
  Nat.add ec27162_7006_1_1054 ec27162_7006_1_1477

omit g in
@[reducible] noncomputable def ec27162_7006_1_1676 :
    Nat :=
  ec27162_7006_1_41 ec27162_7006_1_1669

omit g in
@[reducible] noncomputable def ec27162_7006_1_1678 :
    Nat :=
  Nat.add ec27162_7006_1_1459 ec27162_7006_1_1152

omit g in
@[reducible] noncomputable def ec27162_7006_1_1679 :
    Nat :=
  ec27162_7006_1_16 ec27162_7006_1_1672

omit g in
@[reducible] noncomputable def ec27162_7006_1_1683 :
    Nat :=
  Nat.add ec27162_7006_1_1487 ec27162_7006_1_1085

omit g in
@[reducible] noncomputable def ec27162_7006_1_1684 :
    Nat :=
  Nat.add ec27162_7006_1_1049 ec27162_7006_1_1492

omit g in
@[reducible] noncomputable def ec27162_7006_1_1688 :
    Nat :=
  Nat.add ec27162_7006_1_1300 ec27162_7006_1_1452

omit g in
@[reducible] noncomputable def ec27162_7006_1_1691 :
    Nat :=
  Nat.add ec27162_7006_1_1504 ec27162_7006_1_1073

omit g in
@[reducible] noncomputable def ec27162_7006_1_1693 :
    Nat :=
  Nat.add ec27162_7006_1_1540 ec27162_7006_1_982

omit g in
@[reducible] noncomputable def ec27162_7006_1_1695 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8)) ec27162_7006_1_1688

omit g in
@[reducible] noncomputable def ec27162_7006_1_1699 :
    Nat :=
  ec27162_7006_1_41 ec27162_7006_1_1691

omit g in
@[reducible] noncomputable def ec27162_7006_1_1710 :
    Nat :=
  Nat.add ec27162_7006_1_1528 ec27162_7006_1_1109

omit g in
@[reducible] noncomputable def ec27162_7006_1_1748 :
    Nat :=
  Nat.add ec27162_7006_1_1618 ec27162_7006_1_1204

omit g in
@[reducible] noncomputable def ec27162_7006_1_1763 :
    Nat :=
  Nat.add ec27162_7006_1_1028 ec27162_7006_1_1678

omit g in
@[reducible] noncomputable def ec27162_7006_1_1781 :
    Nat :=
  Nat.add ec27162_7006_1_1656 ec27162_7006_1_1291

omit g in
@[reducible] noncomputable def ec27162_7006_1_1783 :
    Nat :=
  Nat.add ec27162_7006_1_1453 ec27162_7006_1_1563

omit g in
@[reducible] noncomputable def ec27162_7006_1_1786 :
    Nat :=
  ec27162_7006_1_41 ec27162_7006_1_1781

omit g in
@[reducible] noncomputable def ec27162_7006_1_1798 :
    Nat :=
  Nat.add ec27162_7006_1_1596 ec27162_7006_1_1474

omit g in
@[reducible] noncomputable def ec27162_7006_1_1820 :
    Nat :=
  Nat.add ec27162_7006_1_1559 ec27162_7006_1_1569

omit g in
@[reducible] noncomputable def ec27162_7006_1_1836 :
    Nat :=
  Nat.add ec27162_7006_1_1576 ec27162_7006_1_1628

omit g in
@[reducible] noncomputable def ec27162_7006_1_1837 :
    Nat :=
  Nat.add ec27162_7006_1_1679 ec27162_7006_1_1491

omit g in
@[reducible] noncomputable def ec27162_7006_1_1838 :
    Nat :=
  Nat.add ec27162_7006_1_1710 ec27162_7006_1_1460

omit g in
@[reducible] noncomputable def ec27162_7006_1_1846 :
    Nat :=
  Nat.add ec27162_7006_1_1548 ec27162_7006_1_1676

omit g in
@[reducible] noncomputable def ec27162_7006_1_1861 :
    Nat :=
  Nat.add ec27162_7006_1_1642 ec27162_7006_1_1631

omit g in
@[reducible] noncomputable def ec27162_7006_1_1868 :
    Nat :=
  Nat.add ec27162_7006_1_1570 ec27162_7006_1_1695

omit g in
@[reducible] noncomputable def ec27162_7006_1_1900 :
    Nat :=
  Nat.add ec27162_7006_1_1620 ec27162_7006_1_1786

omit g in
@[reducible] noncomputable def ec27162_7006_1_1908 :
    Nat :=
  Nat.add ec27162_7006_1_1748 ec27162_7006_1_1693

omit g in
@[reducible] noncomputable def ec27162_7006_1_1911 :
    Nat :=
  Nat.add ec27162_7006_1_1481 ec27162_7006_1_1836

omit g in
@[reducible] noncomputable def ec27162_7006_1_1912 :
    Nat :=
  Nat.add ec27162_7006_1_1485 ec27162_7006_1_1838

omit g in
@[reducible] noncomputable def ec27162_7006_1_1916 :
    Nat :=
  Nat.add ec27162_7006_1_1683 ec27162_7006_1_1783

omit g in
@[reducible] noncomputable def ec27162_7006_1_1929 :
    Nat :=
  Nat.add ec27162_7006_1_1699 ec27162_7006_1_1820

omit g in
@[reducible] noncomputable def ec27162_7006_1_1947 :
    Nat :=
  Nat.add ec27162_7006_1_1846 ec27162_7006_1_1798

omit g in
@[reducible] noncomputable def ec27162_7006_1_1953 :
    Nat :=
  Nat.add ec27162_7006_1_1684 ec27162_7006_1_1908

omit g in
@[reducible] noncomputable def ec27162_7006_1_1974 :
    Nat :=
  Nat.add ec27162_7006_1_1837 ec27162_7006_1_1900

omit g in
@[reducible] noncomputable def ec27162_7006_1_2012 :
    Nat :=
  Nat.add ec27162_7006_1_1868 ec27162_7006_1_1929

omit g in
@[reducible] noncomputable def ec27162_7006_1_2043 :
    Nat :=
  Nat.add ec27162_7006_1_1916 ec27162_7006_1_1912

omit g in
@[reducible] noncomputable def ec27162_7006_1_2061 :
    Nat :=
  Nat.add ec27162_7006_1_1911 ec27162_7006_1_1953

omit g in
@[reducible] noncomputable def ec27162_7006_1_2073 :
    Nat :=
  Nat.add ec27162_7006_1_1861 ec27162_7006_1_1974

omit g in
@[reducible] noncomputable def ec27162_7006_1_2119 :
    Nat :=
  Nat.add ec27162_7006_1_1947 ec27162_7006_1_2012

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

@[reducible] noncomputable def ec74239_1292_1_82 :
    Nat :=
  ec74239_1292_1_73 ec74239_1292_1_8

@[reducible] noncomputable def ec74239_1292_1_103 :
    Nat :=
  ec74239_1292_1_89 ec74239_1292_1_5

@[reducible] noncomputable def ec74239_1292_1_110 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec74239_1292_1_103

@[reducible] noncomputable def ec74239_1292_1_132 :
    Nat :=
  ec74239_1292_1_87 ec74239_1292_1_76

@[reducible] noncomputable def ec74239_1292_1_134 :
    Nat :=
  ec74239_1292_1_89 ec74239_1292_1_76

@[reducible] noncomputable def ec74239_1292_1_139 :
    Nat :=
  Nat.add ec74239_1292_1_94 ec74239_1292_1_82

@[reducible] noncomputable def ec74239_1292_1_165 :
    Nat :=
  Nat.add ec74239_1292_1_128 ec74239_1292_1_132

@[reducible] noncomputable def ec74239_1292_1_168 :
    Nat :=
  ec74239_1292_1_7 ec74239_1292_1_165

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


