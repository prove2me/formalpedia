-- Prove2me | Definitions.hex_51.hex_3a.Def_OAIQ844VE291
-- name    : OAIQ844VE291
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:11:15.692907+00:00
-- url     : https://prove2.me/theorems/513a96bf-05cb-503b-9aa4-b64da8be10eb
-- title:
--   Definitions bundle OAIQ844VE291 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 230 declarations of OpenAI's Lean: 209 definitions and 21 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_64`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_73`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1000`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1007`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1009`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1031`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1054`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1080`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1089`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1090`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1108`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1114`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1127`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1167`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1172`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1180`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1228`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1230`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1237`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1241`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1243`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1247`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1255`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1260`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1269`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1271`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1276`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1285`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1293`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1295`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1298`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1299`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1301`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1314`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1315`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1316`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1324`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1327`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1331`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1335` and 169 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeDimensions`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeDimensions.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE276`, `OAIQ844VE277`, `OAIQ844VE279`, `OAIQ844VE280`, `OAIQ844VE281` and `OAIQ844VE283` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE300`, `OAIQ844VE301`, `OAIQ844VE302`, `OAIQ844VE303`, `OAIQ844VE304`, `OAIQ844VE305` and `OAIQ844VE307`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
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
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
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
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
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
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9d.hex_b4.Def_OAIQ844VE276
import Definitions.hex_f6.hex_9d.Def_OAIQ844VE277
import Definitions.hex_38.hex_e3.Def_OAIQ844VE279
import Definitions.hex_38.hex_e9.Def_OAIQ844VE280
import Definitions.hex_69.hex_84.Def_OAIQ844VE281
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
@[reducible] noncomputable def ec73929_4268_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec73929_4268_1_56

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73929_4268_1_64

end

/-! ## Single correction -/

omit g [Fact p.Prime] in
theorem ec73929_5836_1_693 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) → Prop} (w : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)), p_1 w → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) p_1 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_5836_1_637 B K H a p ec_h0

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
@[reducible] noncomputable def ec27162_8072_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114572) ec27162_8072_1_29

omit g in
@[reducible] noncomputable def ec27162_8072_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec27162_8072_1_79

omit g in
@[reducible] noncomputable def ec27162_8072_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_52

omit g in
@[reducible] noncomputable def ec27162_8072_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273704972) ec27162_8072_1_64

omit g in
@[reducible] noncomputable def ec27162_8072_1_246 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_219

omit g in
@[reducible] noncomputable def ec27162_8072_1_250 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_186

omit g in
@[reducible] noncomputable def ec27162_8072_1_270 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_219

omit g in
@[reducible] noncomputable def ec27162_8072_1_280 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_186

omit g in
theorem ec27162_8072_1_302 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) ec27162_8072_1_234) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec27162_8072_1_234 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec27162_8072_1_234 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec27162_8072_1_234

omit g in
@[reducible] noncomputable def ec27162_8072_1_305 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34068) ec27162_8072_1_228

omit g in
@[reducible] noncomputable def ec27162_8072_1_313 :
    Nat :=
  ec27162_8072_1_246 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec27162_8072_1_164

omit g in
@[reducible] noncomputable def ec27162_8072_1_320 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_211

omit g in
theorem ec27162_8072_1_324 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) ec27162_8072_1_234) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec27162_8072_1_234 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec27162_8072_1_234 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_234 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec27162_8072_1_234

omit g in
@[reducible] noncomputable def ec27162_8072_1_325 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec27162_8072_1_199

omit g in
@[reducible] noncomputable def ec27162_8072_1_328 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec27162_8072_1_225

omit g in
@[reducible] noncomputable def ec27162_8072_1_329 :
    Nat :=
  ec27162_8072_1_250 (nat_lit 1)

omit g in
theorem ec27162_8072_1_334 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) ec27162_8072_1_234) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec27162_8072_1_234 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec27162_8072_1_234 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 404) ec27162_8072_1_234 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec27162_8072_1_234 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec27162_8072_1_234

omit g in
@[reducible] noncomputable def ec27162_8072_1_335 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235552526344) ec27162_8072_1_175

omit g in
@[reducible] noncomputable def ec27162_8072_1_344 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) ec27162_8072_1_210

omit g in
@[reducible] noncomputable def ec27162_8072_1_347 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11413922895607785104400) ec27162_8072_1_169

omit g in
@[reducible] noncomputable def ec27162_8072_1_350 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec27162_8072_1_207

omit g in
@[reducible] noncomputable def ec27162_8072_1_355 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec27162_8072_1_194

omit g in
@[reducible] noncomputable def ec27162_8072_1_358 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) ec27162_8072_1_212

omit g in
theorem ec27162_8072_1_362 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) ec27162_8072_1_234), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec27162_8072_1_234 s ec27162_8072_1_234 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec27162_8072_1_234

omit g in
@[reducible] noncomputable def ec27162_8072_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3298613220) ec27162_8072_1_165

omit g in
@[reducible] noncomputable def ec27162_8072_1_365 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235556982788) ec27162_8072_1_190

omit g in
@[reducible] noncomputable def ec27162_8072_1_367 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14148703232) ec27162_8072_1_200

omit g in
@[reducible] noncomputable def ec27162_8072_1_373 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_316

omit g in
@[reducible] noncomputable def ec27162_8072_1_377 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_325

omit g in
@[reducible] noncomputable def ec27162_8072_1_378 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_325

omit g in
@[reducible] noncomputable def ec27162_8072_1_381 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_328

omit g in
@[reducible] noncomputable def ec27162_8072_1_393 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_316

omit g in
@[reducible] noncomputable def ec27162_8072_1_395 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_290

omit g in
@[reducible] noncomputable def ec27162_8072_1_408 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_290

omit g in
@[reducible] noncomputable def ec27162_8072_1_433 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_328

omit g in
@[reducible] noncomputable def ec27162_8072_1_445 :
    Nat :=
  ec27162_8072_1_280 ec27162_8072_1_29

omit g in
@[reducible] noncomputable def ec27162_8072_1_455 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11413922895607785104400) ec27162_8072_1_347

omit g in
@[reducible] noncomputable def ec27162_8072_1_459 :
    Nat :=
  ec27162_8072_1_373 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_460 :
    Nat :=
  ec27162_8072_1_377 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_469 :
    Nat :=
  ec27162_8072_1_395 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_475 :
    Nat :=
  ec27162_8072_1_270 ec27162_8072_1_64

omit g in
theorem ec27162_8072_1_486 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_8072_1_290), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 s ec27162_8072_1_290 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 25508) ec27162_8072_1_290

omit g in
@[reducible] noncomputable def ec27162_8072_1_507 :
    Nat :=
  Nat.mul (nat_lit 11258999068426233) ec27162_8072_1_313

omit g in
theorem ec27162_8072_1_509 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_8072_1_290) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_8072_1_290 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_290 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 25508) ec27162_8072_1_290

omit g in
theorem ec27162_8072_1_511 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_8072_1_290) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 25508) ec27162_8072_1_290

omit g in
theorem ec27162_8072_1_514 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_8072_1_290) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_8072_1_290 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_290 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 25508) ec27162_8072_1_290

omit g in
@[reducible] noncomputable def ec27162_8072_1_519 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_320

omit g in
@[reducible] noncomputable def ec27162_8072_1_527 :
    Nat :=
  ec27162_8072_1_381 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_530 :
    Nat :=
  ec27162_8072_1_433 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_534 :
    Nat :=
  ec27162_8072_1_393 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_540 :
    Nat :=
  ec27162_8072_1_378 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_543 :
    Nat :=
  Nat.mul (nat_lit 4528633) ec27162_8072_1_329

omit g in
@[reducible] noncomputable def ec27162_8072_1_547 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) ec27162_8072_1_358

omit g in
@[reducible] noncomputable def ec27162_8072_1_575 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_490

omit g in
@[reducible] noncomputable def ec27162_8072_1_586 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_547

omit g in
@[reducible] noncomputable def ec27162_8072_1_596 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_547

omit g in
@[reducible] noncomputable def ec27162_8072_1_597 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_490

omit g in
@[reducible] noncomputable def ec27162_8072_1_626 :
    Nat :=
  ec27162_8072_1_596 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_633 :
    Nat :=
  ec27162_8072_1_586 (nat_lit 1)

omit g in
theorem ec27162_8072_1_648 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) ec27162_8072_1_490) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_8072_1_490 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_8072_1_490 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17874000) ec27162_8072_1_490

omit g in
@[reducible] noncomputable def ec27162_8072_1_655 :
    Nat :=
  ec27162_8072_1_373 ec27162_8072_1_53

omit g in
@[reducible] noncomputable def ec27162_8072_1_661 :
    Nat :=
  Nat.mul (nat_lit 5865) ec27162_8072_1_469

omit g in
@[reducible] noncomputable def ec27162_8072_1_662 :
    Nat :=
  ec27162_8072_1_381 ec27162_8072_1_65

omit g in
@[reducible] noncomputable def ec27162_8072_1_681 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_519

omit g in
@[reducible] noncomputable def ec27162_8072_1_692 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_445

omit g in
theorem ec27162_8072_1_693 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) ec27162_8072_1_490) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_8072_1_490 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec27162_8072_1_490 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_490 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17874000) ec27162_8072_1_490

omit g in
@[reducible] noncomputable def ec27162_8072_1_694 :
    Nat :=
  ec27162_8072_1_377 ec27162_8072_1_116

omit g in
@[reducible] noncomputable def ec27162_8072_1_703 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11413922895607785104400) ec27162_8072_1_455

omit g in
@[reducible] noncomputable def ec27162_8072_1_705 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_475

omit g in
@[reducible] noncomputable def ec27162_8072_1_714 :
    Nat :=
  Nat.mul (nat_lit 7) ec27162_8072_1_540

omit g in
theorem ec27162_8072_1_715 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) ec27162_8072_1_490) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_8072_1_490 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec27162_8072_1_490 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_490 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17874000) ec27162_8072_1_490

omit g in
@[reducible] noncomputable def ec27162_8072_1_717 :
    Nat :=
  Nat.mul (nat_lit 69) ec27162_8072_1_534

omit g in
@[reducible] noncomputable def ec27162_8072_1_722 :
    Nat :=
  ec27162_8072_1_393 ec27162_8072_1_53

omit g in
@[reducible] noncomputable def ec27162_8072_1_740 :
    Nat :=
  ec27162_8072_1_378 ec27162_8072_1_116

omit g in
@[reducible] noncomputable def ec27162_8072_1_743 :
    Nat :=
  ec27162_8072_1_408 ec27162_8072_1_16

omit g in
theorem ec27162_8072_1_750 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) ec27162_8072_1_490), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_8072_1_490 s ec27162_8072_1_490 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17874000) ec27162_8072_1_490

omit g in
@[reducible] noncomputable def ec27162_8072_1_752 :
    Nat :=
  ec27162_8072_1_575 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_757 :
    Nat :=
  Nat.mul (nat_lit 20493) ec27162_8072_1_530

omit g in
@[reducible] noncomputable def ec27162_8072_1_768 :
    Nat → Nat :=
  Nat.add ec27162_8072_1_661

omit g in
@[reducible] noncomputable def ec27162_8072_1_809 :
    Nat :=
  ec27162_8072_1_377 ec27162_8072_1_199

omit g in
@[reducible] noncomputable def ec27162_8072_1_811 :
    Nat :=
  ec27162_8072_1_596 ec27162_8072_1_83

omit g in
@[reducible] noncomputable def ec27162_8072_1_817 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_681

omit g in
@[reducible] noncomputable def ec27162_8072_1_825 :
    Nat :=
  ec27162_8072_1_381 ec27162_8072_1_225

omit g in
@[reducible] noncomputable def ec27162_8072_1_831 :
    Nat :=
  ec27162_8072_1_586 ec27162_8072_1_83

omit g in
@[reducible] noncomputable def ec27162_8072_1_835 :
    Nat :=
  ec27162_8072_1_378 ec27162_8072_1_199

omit g in
@[reducible] noncomputable def ec27162_8072_1_854 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11413922895607785104400) ec27162_8072_1_703

omit g in
@[reducible] noncomputable def ec27162_8072_1_860 :
    Nat :=
  ec27162_8072_1_393 ec27162_8072_1_164

omit g in
@[reducible] noncomputable def ec27162_8072_1_861 :
    Nat :=
  ec27162_8072_1_373 ec27162_8072_1_164

omit g in
@[reducible] noncomputable def ec27162_8072_1_878 :
    Nat :=
  ec27162_8072_1_575 ec27162_8072_1_99

omit g in
@[reducible] noncomputable def ec27162_8072_1_881 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_655

omit g in
@[reducible] noncomputable def ec27162_8072_1_891 :
    Nat :=
  Nat.mul (nat_lit 20493) ec27162_8072_1_752

omit g in
@[reducible] noncomputable def ec27162_8072_1_898 :
    Nat :=
  Nat.mul (nat_lit 69) ec27162_8072_1_752

omit g in
@[reducible] noncomputable def ec27162_8072_1_909 :
    Nat :=
  ec27162_8072_1_433 ec27162_8072_1_225

omit g in
@[reducible] noncomputable def ec27162_8072_1_917 :
    Nat :=
  ec27162_8072_1_395 ec27162_8072_1_176

omit g in
@[reducible] noncomputable def ec27162_8072_1_918 :
    Nat :=
  ec27162_8072_1_408 ec27162_8072_1_176

omit g in
@[reducible] noncomputable def ec27162_8072_1_922 :
    Nat :=
  ec27162_8072_1_597 ec27162_8072_1_99

omit g in
@[reducible] noncomputable def ec27162_8072_1_924 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_694

omit g in
@[reducible] noncomputable def ec27162_8072_1_932 :
    Nat → Nat :=
  Nat.add ec27162_8072_1_891

omit g in
@[reducible] noncomputable def ec27162_8072_1_947 :
    Nat → Nat :=
  Nat.add ec27162_8072_1_898

omit g in
@[reducible] noncomputable def ec27162_8072_1_959 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_909

omit g in
@[reducible] noncomputable def ec27162_8072_1_963 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11413922895607785104400) ec27162_8072_1_854

omit g in
@[reducible] noncomputable def ec27162_8072_1_968 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_817

omit g in
@[reducible] noncomputable def ec27162_8072_1_970 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_8072_1_918

omit g in
@[reducible] noncomputable def ec27162_8072_1_972 :
    Nat :=
  ec27162_8072_1_597 ec27162_8072_1_205

omit g in
@[reducible] noncomputable def ec27162_8072_1_975 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_831

omit g in
@[reducible] noncomputable def ec27162_8072_1_977 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_922

omit g in
@[reducible] noncomputable def ec27162_8072_1_979 :
    Nat :=
  ec27162_8072_1_586 ec27162_8072_1_212

omit g in
@[reducible] noncomputable def ec27162_8072_1_1000 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_878

omit g in
@[reducible] noncomputable def ec27162_8072_1_1007 :
    Nat :=
  ec27162_8072_1_575 ec27162_8072_1_205

omit g in
@[reducible] noncomputable def ec27162_8072_1_1009 :
    Nat :=
  Nat.mul (nat_lit 12800) ec27162_8072_1_825

omit g in
@[reducible] noncomputable def ec27162_8072_1_1031 :
    Nat :=
  ec27162_8072_1_586 ec27162_8072_1_358

omit g in
@[reducible] noncomputable def ec27162_8072_1_1054 :
    Nat :=
  ec27162_8072_1_575 ec27162_8072_1_289

omit g in
@[reducible] noncomputable def ec27162_8072_1_1080 :
    Nat :=
  ec27162_8072_1_596 ec27162_8072_1_358

omit g in
@[reducible] noncomputable def ec27162_8072_1_1089 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_968

omit g in
@[reducible] noncomputable def ec27162_8072_1_1090 :
    Nat :=
  ec27162_8072_1_597 ec27162_8072_1_289

omit g in
@[reducible] noncomputable def ec27162_8072_1_1108 :
    Nat :=
  Nat.mul (nat_lit 1280) ec27162_8072_1_1090

omit g in
@[reducible] noncomputable def ec27162_8072_1_1114 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_1080

omit g in
@[reducible] noncomputable def ec27162_8072_1_1127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1089

omit g in
@[reducible] noncomputable def ec27162_8072_1_1167 :
    Nat :=
  Nat.add ec27162_8072_1_543 ec27162_8072_1_692

omit g in
@[reducible] noncomputable def ec27162_8072_1_1172 :
    Nat :=
  Nat.add ec27162_8072_1_507 ec27162_8072_1_705

omit g in
@[reducible] noncomputable def ec27162_8072_1_1180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1127

omit g in
@[reducible] noncomputable def ec27162_8072_1_1228 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1180

omit g in
@[reducible] noncomputable def ec27162_8072_1_1230 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1228

omit g in
@[reducible] noncomputable def ec27162_8072_1_1237 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1228

omit g in
@[reducible] noncomputable def ec27162_8072_1_1241 :
    Nat :=
  ec27162_8072_1_1230 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1243 :
    Nat :=
  ec27162_8072_1_1237 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1247 :
    Nat :=
  Nat.add ec27162_8072_1_809 ec27162_8072_1_740

omit g in
@[reducible] noncomputable def ec27162_8072_1_1255 :
    Nat :=
  Nat.add ec27162_8072_1_717 ec27162_8072_1_881

omit g in
@[reducible] noncomputable def ec27162_8072_1_1260 :
    Nat :=
  Nat.add ec27162_8072_1_917 ec27162_8072_1_743

omit g in
@[reducible] noncomputable def ec27162_8072_1_1269 :
    Nat :=
  Nat.add ec27162_8072_1_722 ec27162_8072_1_861

omit g in
@[reducible] noncomputable def ec27162_8072_1_1271 :
    Nat :=
  Nat.add ec27162_8072_1_924 ec27162_8072_1_714

omit g in
@[reducible] noncomputable def ec27162_8072_1_1276 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec27162_8072_1_195 (ec27162_8072_1_1143 K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1285 :
    Nat :=
  ec27162_8072_1_768 ec27162_8072_1_970

omit g in
@[reducible] noncomputable def ec27162_8072_1_1293 :
    Nat :=
  Nat.add ec27162_8072_1_959 ec27162_8072_1_662

omit g in
@[reducible] noncomputable def ec27162_8072_1_1295 :
    Nat :=
  ec27162_8072_1_1237 ec27162_8072_1_52

omit g in
@[reducible] noncomputable def ec27162_8072_1_1298 :
    Nat :=
  ec27162_8072_1_1230 ec27162_8072_1_52

omit g in
@[reducible] noncomputable def ec27162_8072_1_1299 :
    Nat :=
  Nat.add ec27162_8072_1_757 ec27162_8072_1_1009

omit g in
@[reducible] noncomputable def ec27162_8072_1_1301 :
    Nat :=
  Nat.add ec27162_8072_1_626 ec27162_8072_1_975

omit g in
@[reducible] noncomputable def ec27162_8072_1_1314 :
    Nat :=
  ec27162_8072_1_82 ec27162_8072_1_1247

omit g in
@[reducible] noncomputable def ec27162_8072_1_1315 :
    Nat :=
  ec27162_8072_1_88 ec27162_8072_1_1260

omit g in
@[reducible] noncomputable def ec27162_8072_1_1316 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_1269

omit g in
@[reducible] noncomputable def ec27162_8072_1_1324 :
    Nat :=
  ec27162_8072_1_947 ec27162_8072_1_977

omit g in
@[reducible] noncomputable def ec27162_8072_1_1327 :
    Nat :=
  Nat.mul (nat_lit 70) ec27162_8072_1_1295

omit g in
@[reducible] noncomputable def ec27162_8072_1_1331 :
    Nat :=
  Nat.add ec27162_8072_1_811 ec27162_8072_1_979

omit g in
@[reducible] noncomputable def ec27162_8072_1_1335 :
    Nat :=
  ec27162_8072_1_1230 ec27162_8072_1_211

omit g in
@[reducible] noncomputable def ec27162_8072_1_1338 :
    Nat :=
  Nat.mul (nat_lit 281474976710656) ec27162_8072_1_1298

omit g in
@[reducible] noncomputable def ec27162_8072_1_1339 :
    Nat :=
  ec27162_8072_1_1237 ec27162_8072_1_211

omit g in
@[reducible] noncomputable def ec27162_8072_1_1341 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_8072_1_1295

omit g in
@[reducible] noncomputable def ec27162_8072_1_1347 :
    Nat :=
  ec27162_8072_1_100 ec27162_8072_1_1293

omit g in
@[reducible] noncomputable def ec27162_8072_1_1357 :
    Nat :=
  ec27162_8072_1_82 ec27162_8072_1_1299

omit g in
@[reducible] noncomputable def ec27162_8072_1_1381 :
    Nat :=
  ec27162_8072_1_1237 ec27162_8072_1_320

omit g in
@[reducible] noncomputable def ec27162_8072_1_1386 :
    Nat :=
  ec27162_8072_1_1230 ec27162_8072_1_320

omit g in
@[reducible] noncomputable def ec27162_8072_1_1391 :
    Nat :=
  Nat.add ec27162_8072_1_1114 ec27162_8072_1_633

omit g in
@[reducible] noncomputable def ec27162_8072_1_1404 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 140737488355327999999999929)) ec27162_8072_1_1341

omit g in
@[reducible] noncomputable def ec27162_8072_1_1405 :
    Nat :=
  ec27162_8072_1_100 ec27162_8072_1_1324

omit g in
@[reducible] noncomputable def ec27162_8072_1_1411 :
    Nat :=
  ec27162_8072_1_82 ec27162_8072_1_1331

omit g in
@[reducible] noncomputable def ec27162_8072_1_1418 :
    Nat :=
  ec27162_8072_1_1230 ec27162_8072_1_519

omit g in
@[reducible] noncomputable def ec27162_8072_1_1432 :
    Nat :=
  Nat.add ec27162_8072_1_1000 ec27162_8072_1_1054

omit g in
@[reducible] noncomputable def ec27162_8072_1_1440 :
    Nat :=
  ec27162_8072_1_932 ec27162_8072_1_1108

omit g in
@[reducible] noncomputable def ec27162_8072_1_1442 :
    Nat :=
  ec27162_8072_1_1237 ec27162_8072_1_519

omit g in
theorem ec27162_8072_1_1461 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1463 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_1418

omit g in
@[reducible] noncomputable def ec27162_8072_1_1467 :
    Nat :=
  ec27162_8072_1_1230 ec27162_8072_1_681

omit g in
theorem ec27162_8072_1_1468 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1469 :
    Nat :=
  ec27162_8072_1_1237 ec27162_8072_1_681

omit g in
@[reducible] noncomputable def ec27162_8072_1_1473 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)

omit g in
theorem ec27162_8072_1_1477 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_186 d) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K)

omit g in
theorem ec27162_8072_1_1478 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273704972) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273704972) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273704972) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_219 d) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1483 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1492 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_1440

omit g in
@[reducible] noncomputable def ec27162_8072_1_1519 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec27162_8072_1_1467

omit g in
@[reducible] noncomputable def ec27162_8072_1_1521 :
    Nat :=
  ec27162_8072_1_1230 ec27162_8072_1_817

omit g in
@[reducible] noncomputable def ec27162_8072_1_1530 :
    Nat :=
  ec27162_8072_1_1237 ec27162_8072_1_817

omit g in
@[reducible] noncomputable def ec27162_8072_1_1545 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ ec27162_8072_1_502 (ec27162_8072_1_1325 B K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1551 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_502 (ec27162_8072_1_1319 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1569 :
    Nat :=
  ec27162_8072_1_1230 ec27162_8072_1_968

omit g in
@[reducible] noncomputable def ec27162_8072_1_1570 :
    Nat :=
  ec27162_8072_1_1237 ec27162_8072_1_968

omit g in
theorem ec27162_8072_1_1586 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec27162_8072_1_328 ec27162_8072_1_1361 ec27162_8072_1_328 ec27162_8072_1_1361 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1382920) ec27162_8072_1_328 ec27162_8072_1_1361

omit g in
@[reducible] noncomputable def ec27162_8072_1_1588 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 34068) ec27162_8072_1_305 ec27162_8072_1_1385

omit g in
@[reducible] noncomputable def ec27162_8072_1_1589 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12808) ec27162_8072_1_344 ec27162_8072_1_1366

omit g in
@[reducible] noncomputable def ec27162_8072_1_1590 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec27162_8072_1_328 ec27162_8072_1_1361

omit g in
@[reducible] noncomputable def ec27162_8072_1_1613 :
    Nat :=
  ec27162_8072_1_1237 ec27162_8072_1_1089

omit g in
@[reducible] noncomputable def ec27162_8072_1_1625 :
    Nat :=
  ec27162_8072_1_1230 ec27162_8072_1_1089

omit g in
theorem ec27162_8072_1_1627 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1590 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1590 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_8072_1_1590

omit g in
@[reducible] noncomputable def ec27162_8072_1_1645 :
    Nat :=
  ec27162_8072_1_1230 ec27162_8072_1_1127

omit g in
@[reducible] noncomputable def ec27162_8072_1_1652 :
    Nat :=
  ec27162_8072_1_1237 ec27162_8072_1_1127

omit g in
@[reducible] noncomputable def ec27162_8072_1_1675 :
    Nat :=
  ec27162_8072_1_1237 ec27162_8072_1_1180

omit g in
@[reducible] noncomputable def ec27162_8072_1_1684 :
    Nat :=
  ec27162_8072_1_1230 ec27162_8072_1_1180

omit g in
@[reducible] noncomputable def ec27162_8072_1_1738 :
    Nat :=
  Nat.add ec27162_8072_1_1432 ec27162_8072_1_972

omit g in
@[reducible] noncomputable def ec27162_8072_1_1802 :
    Nat :=
  ec27162_8072_1_57 ec27162_8072_1_1738

omit g in
@[reducible] noncomputable def ec27162_8072_1_1882 :
    Nat :=
  Nat.add ec27162_8072_1_1285 ec27162_8072_1_1315

omit g in
@[reducible] noncomputable def ec27162_8072_1_1965 :
    Nat :=
  Nat.add ec27162_8072_1_1301 ec27162_8072_1_1391

omit g in
@[reducible] noncomputable def ec27162_8072_1_1994 :
    Nat :=
  Nat.add ec27162_8072_1_1335 ec27162_8072_1_1381

omit g in
@[reducible] noncomputable def ec27162_8072_1_2027 :
    Nat :=
  Nat.add ec27162_8072_1_1519 ec27162_8072_1_1243

omit g in
@[reducible] noncomputable def ec27162_8072_1_2032 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_1994

omit g in
@[reducible] noncomputable def ec27162_8072_1_2046 :
    Nat :=
  Nat.add ec27162_8072_1_1463 ec27162_8072_1_1327

omit g in
@[reducible] noncomputable def ec27162_8072_1_2051 :
    Nat :=
  Nat.add ec27162_8072_1_1338 ec27162_8072_1_1469

omit g in
@[reducible] noncomputable def ec27162_8072_1_2054 :
    Nat :=
  ec27162_8072_1_121 ec27162_8072_1_2027

omit g in
@[reducible] noncomputable def ec27162_8072_1_2084 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 499999999999)) ec27162_8072_1_2051

omit g in
@[reducible] noncomputable def ec27162_8072_1_2097 :
    Nat :=
  Nat.add ec27162_8072_1_1386 ec27162_8072_1_1530

omit g in
@[reducible] noncomputable def ec27162_8072_1_2107 :
    Nat :=
  Nat.add ec27162_8072_1_1241 ec27162_8072_1_1675

omit g in
@[reducible] noncomputable def ec27162_8072_1_2114 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_2097

omit g in
@[reducible] noncomputable def ec27162_8072_1_2134 :
    Nat :=
  Nat.add ec27162_8072_1_1569 ec27162_8072_1_1442

omit g in
@[reducible] noncomputable def ec27162_8072_1_2144 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_2107

omit g in
@[reducible] noncomputable def ec27162_8072_1_2162 :
    Nat :=
  Nat.add ec27162_8072_1_1684 ec27162_8072_1_1339

omit g in
@[reducible] noncomputable def ec27162_8072_1_2179 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_2134

omit g in
@[reducible] noncomputable def ec27162_8072_1_2191 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_2162

omit g in
@[reducible] noncomputable def ec27162_8072_1_2215 :
    Nat :=
  Nat.add ec27162_8072_1_1613 ec27162_8072_1_1570

omit g in
@[reducible] noncomputable def ec27162_8072_1_2257 :
    Nat :=
  Nat.add ec27162_8072_1_1625 ec27162_8072_1_1652

omit g in
@[reducible] noncomputable def ec27162_8072_1_2295 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_2257

omit g in
@[reducible] noncomputable def ec27162_8072_1_2302 :
    Nat :=
  Nat.add ec27162_8072_1_1492 ec27162_8072_1_1802

omit g in
theorem ec27162_8072_1_2323 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) ec27162_8072_1_64 ec27162_8072_1_674 :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 45035996273704972) ec27162_8072_1_219 (ec27162_8072_1_1311 H K) ec27162_8072_1_64 (ec27162_8072_1_769 H K) ec27162_8072_1_674 (ec27162_8072_1_1468 H K)

omit g in
theorem ec27162_8072_1_2325 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) ec27162_8072_1_29 ec27162_8072_1_604 :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18114572) ec27162_8072_1_186 (ec27162_8072_1_1307 H K) ec27162_8072_1_29 (ec27162_8072_1_769 H K) ec27162_8072_1_604 (ec27162_8072_1_1461 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2333 :
    Nat :=
  Nat.add ec27162_8072_1_1404 ec27162_8072_1_2046

omit g in
@[reducible] noncomputable def ec27162_8072_1_2465 :
    Nat :=
  Nat.add ec27162_8072_1_1521 ec27162_8072_1_2215

omit g in
@[reducible] noncomputable def ec27162_8072_1_2485 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_2465

omit g in
@[reducible] noncomputable def ec27162_8072_1_2519 :
    Nat :=
  Nat.add ec27162_8072_1_2084 ec27162_8072_1_2054

omit g in
@[reducible] noncomputable def ec27162_8072_1_2541 :
    Nat :=
  Nat.add ec27162_8072_1_2144 ec27162_8072_1_2032

omit g in
@[reducible] noncomputable def ec27162_8072_1_2658 :
    Nat :=
  Nat.add ec27162_8072_1_2191 ec27162_8072_1_2485

omit g in
@[reducible] noncomputable def ec27162_8072_1_2673 :
    Nat :=
  Nat.add ec27162_8072_1_2114 ec27162_8072_1_2519

omit g in
@[reducible] noncomputable def ec27162_8072_1_2688 :
    Nat :=
  Nat.add ec27162_8072_1_2295 ec27162_8072_1_2541

omit g in
@[reducible] noncomputable def ec27162_8072_1_2743 :
    Nat :=
  Nat.add ec27162_8072_1_2179 ec27162_8072_1_2658

omit g in
@[reducible] noncomputable def ec27162_8072_1_2771 :
    Nat :=
  Nat.add ec27162_8072_1_2333 ec27162_8072_1_2688

omit g in
@[reducible] noncomputable def ec27162_8072_1_2842 :
    Nat :=
  Nat.add ec27162_8072_1_2743 ec27162_8072_1_2673

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeDimensions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probe dimensions

We need the logarithmic aspect ratio under control relative to the channel count,
and the dimensions polynomial (of arbitrary fixed growth rate) as functions of `T`.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (log)
open Filter OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

@[reducible] noncomputable def ec4053_686_1_337 :
    Nat :=
  ec4053_686_1_15 ec4053_686_1_323

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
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

@[reducible] noncomputable def ec74239_1547_1_217 :
    Nat :=
  Nat.add ec74239_1547_1_195 (nat_lit 0)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


