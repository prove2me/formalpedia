-- Prove2me | Definitions.hex_76.hex_d2.Def_OAIQ844VE301
-- name    : OAIQ844VE301
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:21:57.980871+00:00
-- url     : https://prove2.me/theorems/76d2fda7-2e44-5bbd-ad2d-3d0add9e6730
-- title:
--   Definitions bundle OAIQ844VE301 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 268 declarations of OpenAI's Lean: 262 definitions and 6 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_84`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1001`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1004`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1005`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1006`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1008`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1011`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1013`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1015`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1017`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1025`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1026`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1033`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1034`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1035`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1036`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1039`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1041`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1044`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1049`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1050`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1056`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1058`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1060`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1061`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1063`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1068`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1070`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1072`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1074`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1077`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1082`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1083`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1084`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1085`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1086`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1091`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1096`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1097`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1100` and 222 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE290`, `OAIQ844VE291`, `OAIQ844VE293` and `OAIQ844VE296` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE315`, `OAIQ844VE316`, `OAIQ844VE317`, `OAIQ844VE318`, `OAIQ844VE319`, `OAIQ844VE320`, `OAIQ844VE321`, `OAIQ844VE322`, `OAIQ844VE323`, `OAIQ844VE324`, `OAIQ844VE325` and `OAIQ844VE326`.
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
import Definitions.hex_43.hex_0f.Def_OAIQ844VE293
import Definitions.hex_74.hex_52.Def_OAIQ844VE296

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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
@[reducible] noncomputable def ec73929_4268_1_84 :
    Nat :=
  ec73929_4268_1_73 ec73929_4268_1_11

end

/-! ## Single correction -/

omit g [Fact p.Prime] in
theorem ec73929_5836_1_748 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E D' E' : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) D E f → @LE.le.{0} Real Real.instLE D D' → @LE.le.{0} Real Real.instLE E E' → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) D' E' f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_5836_1_691 B K H a p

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
@[reducible] noncomputable def ec27162_8072_1_301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1604584448) ec27162_8072_1_188

omit g in
@[reducible] noncomputable def ec27162_8072_1_322 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000044) ec27162_8072_1_182

omit g in
@[reducible] noncomputable def ec27162_8072_1_336 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) ec27162_8072_1_224

omit g in
@[reducible] noncomputable def ec27162_8072_1_368 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) ec27162_8072_1_204

omit g in
@[reducible] noncomputable def ec27162_8072_1_372 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_336

omit g in
@[reducible] noncomputable def ec27162_8072_1_394 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_322

omit g in
@[reducible] noncomputable def ec27162_8072_1_412 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_368

omit g in
@[reducible] noncomputable def ec27162_8072_1_428 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_322

omit g in
@[reducible] noncomputable def ec27162_8072_1_432 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_336

omit g in
@[reducible] noncomputable def ec27162_8072_1_437 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_368

omit g in
@[reducible] noncomputable def ec27162_8072_1_446 :
    Nat :=
  ec27162_8072_1_437 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_447 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7236224) ec27162_8072_1_361

omit g in
@[reducible] noncomputable def ec27162_8072_1_450 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88616) ec27162_8072_1_310

omit g in
@[reducible] noncomputable def ec27162_8072_1_452 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) ec27162_8072_1_339

omit g in
@[reducible] noncomputable def ec27162_8072_1_466 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_299

omit g in
@[reducible] noncomputable def ec27162_8072_1_471 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) ec27162_8072_1_360

omit g in
@[reducible] noncomputable def ec27162_8072_1_476 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5179720) ec27162_8072_1_314

omit g in
@[reducible] noncomputable def ec27162_8072_1_485 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_338

omit g in
@[reducible] noncomputable def ec27162_8072_1_488 :
    Nat :=
  ec27162_8072_1_432 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_491 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 335240) ec27162_8072_1_337

omit g in
@[reducible] noncomputable def ec27162_8072_1_501 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_298

omit g in
@[reducible] noncomputable def ec27162_8072_1_510 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) ec27162_8072_1_353

omit g in
@[reducible] noncomputable def ec27162_8072_1_516 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) ec27162_8072_1_304

omit g in
@[reducible] noncomputable def ec27162_8072_1_520 :
    Nat :=
  ec27162_8072_1_394 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_526 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33960960) ec27162_8072_1_306

omit g in
@[reducible] noncomputable def ec27162_8072_1_536 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) ec27162_8072_1_331

omit g in
@[reducible] noncomputable def ec27162_8072_1_548 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_307

omit g in
@[reducible] noncomputable def ec27162_8072_1_552 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_471

omit g in
@[reducible] noncomputable def ec27162_8072_1_554 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_491

omit g in
@[reducible] noncomputable def ec27162_8072_1_556 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_548

omit g in
@[reducible] noncomputable def ec27162_8072_1_562 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_491

omit g in
@[reducible] noncomputable def ec27162_8072_1_570 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_536

omit g in
@[reducible] noncomputable def ec27162_8072_1_574 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_485

omit g in
@[reducible] noncomputable def ec27162_8072_1_576 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_501

omit g in
@[reducible] noncomputable def ec27162_8072_1_577 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_548

omit g in
@[reducible] noncomputable def ec27162_8072_1_578 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_466

omit g in
@[reducible] noncomputable def ec27162_8072_1_579 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_501

omit g in
@[reducible] noncomputable def ec27162_8072_1_582 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_516

omit g in
@[reducible] noncomputable def ec27162_8072_1_583 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_536

omit g in
@[reducible] noncomputable def ec27162_8072_1_584 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_516

omit g in
@[reducible] noncomputable def ec27162_8072_1_585 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_452

omit g in
@[reducible] noncomputable def ec27162_8072_1_587 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_471

omit g in
@[reducible] noncomputable def ec27162_8072_1_589 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_466

omit g in
@[reducible] noncomputable def ec27162_8072_1_592 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_452

omit g in
@[reducible] noncomputable def ec27162_8072_1_593 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_485

omit g in
@[reducible] noncomputable def ec27162_8072_1_600 :
    Nat :=
  ec27162_8072_1_578 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_611 :
    Nat :=
  Nat.mul (nat_lit 4528633) ec27162_8072_1_446

omit g in
@[reducible] noncomputable def ec27162_8072_1_612 :
    Nat :=
  ec27162_8072_1_562 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_632 :
    Nat :=
  ec27162_8072_1_576 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_637 :
    Nat :=
  ec27162_8072_1_570 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_638 :
    Nat :=
  ec27162_8072_1_412 ec27162_8072_1_36

omit g in
@[reducible] noncomputable def ec27162_8072_1_639 :
    Nat :=
  ec27162_8072_1_552 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_640 :
    Nat :=
  Nat.mul (nat_lit 11258999068426233) ec27162_8072_1_488

omit g in
@[reducible] noncomputable def ec27162_8072_1_641 :
    Nat :=
  ec27162_8072_1_437 ec27162_8072_1_36

omit g in
@[reducible] noncomputable def ec27162_8072_1_645 :
    Nat :=
  ec27162_8072_1_372 ec27162_8072_1_6

omit g in
@[reducible] noncomputable def ec27162_8072_1_654 :
    Nat :=
  ec27162_8072_1_592 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_659 :
    Nat :=
  ec27162_8072_1_394 ec27162_8072_1_54

omit g in
@[reducible] noncomputable def ec27162_8072_1_668 :
    Nat :=
  ec27162_8072_1_593 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_675 :
    Nat :=
  ec27162_8072_1_554 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_680 :
    Nat :=
  ec27162_8072_1_582 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_684 :
    Nat :=
  ec27162_8072_1_428 ec27162_8072_1_54

omit g in
@[reducible] noncomputable def ec27162_8072_1_685 :
    Nat :=
  ec27162_8072_1_589 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_696 :
    Nat :=
  ec27162_8072_1_432 ec27162_8072_1_6

omit g in
@[reducible] noncomputable def ec27162_8072_1_710 :
    Nat :=
  ec27162_8072_1_556 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_731 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec27162_8072_1_520

omit g in
@[reducible] noncomputable def ec27162_8072_1_738 :
    Nat :=
  ec27162_8072_1_585 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_751 :
    Nat :=
  ec27162_8072_1_579 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_802 :
    Nat :=
  ec27162_8072_1_552 ec27162_8072_1_94

omit g in
@[reducible] noncomputable def ec27162_8072_1_804 :
    Nat :=
  ec27162_8072_1_583 ec27162_8072_1_17

omit g in
@[reducible] noncomputable def ec27162_8072_1_807 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_645

omit g in
@[reducible] noncomputable def ec27162_8072_1_812 :
    Nat :=
  ec27162_8072_1_585 ec27162_8072_1_13

omit g in
@[reducible] noncomputable def ec27162_8072_1_813 :
    Nat :=
  Nat.mul (nat_lit 7) ec27162_8072_1_654

omit g in
@[reducible] noncomputable def ec27162_8072_1_815 :
    Nat :=
  ec27162_8072_1_412 ec27162_8072_1_204

omit g in
@[reducible] noncomputable def ec27162_8072_1_823 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_638

omit g in
@[reducible] noncomputable def ec27162_8072_1_829 :
    Nat :=
  Nat.mul (nat_lit 5865) ec27162_8072_1_639

omit g in
@[reducible] noncomputable def ec27162_8072_1_832 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_8072_1_654

omit g in
@[reducible] noncomputable def ec27162_8072_1_836 :
    Nat :=
  ec27162_8072_1_582 ec27162_8072_1_18

omit g in
@[reducible] noncomputable def ec27162_8072_1_839 :
    Nat :=
  ec27162_8072_1_574 ec27162_8072_1_84

omit g in
@[reducible] noncomputable def ec27162_8072_1_841 :
    Nat :=
  Nat.mul (nat_lit 69) ec27162_8072_1_680

omit g in
@[reducible] noncomputable def ec27162_8072_1_842 :
    Nat :=
  Nat.mul (nat_lit 7) ec27162_8072_1_685

omit g in
@[reducible] noncomputable def ec27162_8072_1_843 :
    Nat :=
  ec27162_8072_1_593 ec27162_8072_1_84

omit g in
@[reducible] noncomputable def ec27162_8072_1_846 :
    Nat :=
  Nat.mul (nat_lit 1125899906842624) ec27162_8072_1_751

omit g in
@[reducible] noncomputable def ec27162_8072_1_847 :
    Nat :=
  ec27162_8072_1_577 ec27162_8072_1_73

omit g in
@[reducible] noncomputable def ec27162_8072_1_851 :
    Nat :=
  Nat.mul (nat_lit 621) ec27162_8072_1_710

omit g in
@[reducible] noncomputable def ec27162_8072_1_856 :
    Nat :=
  Nat.mul (nat_lit 452864) ec27162_8072_1_600

omit g in
@[reducible] noncomputable def ec27162_8072_1_859 :
    Nat :=
  ec27162_8072_1_570 ec27162_8072_1_17

omit g in
@[reducible] noncomputable def ec27162_8072_1_867 :
    Nat :=
  ec27162_8072_1_579 ec27162_8072_1_27

omit g in
@[reducible] noncomputable def ec27162_8072_1_868 :
    Nat :=
  Nat.mul (nat_lit 3381) ec27162_8072_1_612

omit g in
@[reducible] noncomputable def ec27162_8072_1_870 :
    Nat :=
  ec27162_8072_1_576 ec27162_8072_1_27

omit g in
@[reducible] noncomputable def ec27162_8072_1_873 :
    Nat :=
  ec27162_8072_1_578 ec27162_8072_1_9

omit g in
@[reducible] noncomputable def ec27162_8072_1_877 :
    Nat :=
  ec27162_8072_1_562 ec27162_8072_1_90

omit g in
@[reducible] noncomputable def ec27162_8072_1_884 :
    Nat :=
  Nat.mul (nat_lit 7) ec27162_8072_1_675

omit g in
@[reducible] noncomputable def ec27162_8072_1_886 :
    Nat :=
  ec27162_8072_1_556 ec27162_8072_1_73

omit g in
@[reducible] noncomputable def ec27162_8072_1_887 :
    Nat :=
  ec27162_8072_1_584 ec27162_8072_1_18

omit g in
@[reducible] noncomputable def ec27162_8072_1_895 :
    Nat :=
  Nat.mul (nat_lit 69) ec27162_8072_1_637

omit g in
@[reducible] noncomputable def ec27162_8072_1_896 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_8072_1_675

omit g in
@[reducible] noncomputable def ec27162_8072_1_901 :
    Nat :=
  Nat.mul (nat_lit 7) ec27162_8072_1_632

omit g in
@[reducible] noncomputable def ec27162_8072_1_905 :
    Nat :=
  Nat.mul (nat_lit 226113) ec27162_8072_1_738

omit g in
@[reducible] noncomputable def ec27162_8072_1_906 :
    Nat :=
  Nat.mul (nat_lit 3381) ec27162_8072_1_668

omit g in
@[reducible] noncomputable def ec27162_8072_1_907 :
    Nat :=
  ec27162_8072_1_587 ec27162_8072_1_94

omit g in
@[reducible] noncomputable def ec27162_8072_1_911 :
    Nat :=
  Nat.mul (nat_lit 621) ec27162_8072_1_639

omit g in
@[reducible] noncomputable def ec27162_8072_1_914 :
    Nat :=
  ec27162_8072_1_372 ec27162_8072_1_224

omit g in
@[reducible] noncomputable def ec27162_8072_1_915 :
    Nat :=
  ec27162_8072_1_428 ec27162_8072_1_182

omit g in
@[reducible] noncomputable def ec27162_8072_1_919 :
    Nat :=
  ec27162_8072_1_589 ec27162_8072_1_9

omit g in
@[reducible] noncomputable def ec27162_8072_1_949 :
    Nat :=
  ec27162_8072_1_554 ec27162_8072_1_231

omit g in
@[reducible] noncomputable def ec27162_8072_1_954 :
    Nat :=
  Nat.mul (nat_lit 50) ec27162_8072_1_847

omit g in
@[reducible] noncomputable def ec27162_8072_1_957 :
    Nat :=
  ec27162_8072_1_583 ec27162_8072_1_226

omit g in
@[reducible] noncomputable def ec27162_8072_1_960 :
    Nat :=
  ec27162_8072_1_592 ec27162_8072_1_180

omit g in
@[reducible] noncomputable def ec27162_8072_1_961 :
    Nat :=
  ec27162_8072_1_589 ec27162_8072_1_185

omit g in
@[reducible] noncomputable def ec27162_8072_1_967 :
    Nat :=
  ec27162_8072_1_574 ec27162_8072_1_162

omit g in
@[reducible] noncomputable def ec27162_8072_1_971 :
    Nat :=
  ec27162_8072_1_582 ec27162_8072_1_209

omit g in
@[reducible] noncomputable def ec27162_8072_1_974 :
    Nat :=
  ec27162_8072_1_570 ec27162_8072_1_226

omit g in
@[reducible] noncomputable def ec27162_8072_1_976 :
    Nat :=
  ec27162_8072_1_576 ec27162_8072_1_206

omit g in
@[reducible] noncomputable def ec27162_8072_1_981 :
    Nat :=
  Nat.add ec27162_8072_1_812 (nat_lit 0)

omit g in
@[reducible] noncomputable def ec27162_8072_1_982 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_839

omit g in
@[reducible] noncomputable def ec27162_8072_1_985 :
    Nat :=
  Nat.add ec27162_8072_1_877 (nat_lit 0)

omit g in
@[reducible] noncomputable def ec27162_8072_1_986 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_8072_1_804

omit g in
@[reducible] noncomputable def ec27162_8072_1_990 :
    Nat :=
  Nat.mul (nat_lit 50) ec27162_8072_1_907

omit g in
@[reducible] noncomputable def ec27162_8072_1_995 :
    Nat :=
  ec27162_8072_1_585 ec27162_8072_1_180

omit g in
@[reducible] noncomputable def ec27162_8072_1_998 :
    Nat :=
  ec27162_8072_1_577 ec27162_8072_1_201

omit g in
@[reducible] noncomputable def ec27162_8072_1_1001 :
    Nat :=
  ec27162_8072_1_579 ec27162_8072_1_206

omit g in
@[reducible] noncomputable def ec27162_8072_1_1004 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_8072_1_887

omit g in
@[reducible] noncomputable def ec27162_8072_1_1005 :
    Nat :=
  ec27162_8072_1_556 ec27162_8072_1_201

omit g in
@[reducible] noncomputable def ec27162_8072_1_1006 :
    Nat :=
  ec27162_8072_1_578 ec27162_8072_1_185

omit g in
@[reducible] noncomputable def ec27162_8072_1_1008 :
    Nat :=
  ec27162_8072_1_552 ec27162_8072_1_215

omit g in
@[reducible] noncomputable def ec27162_8072_1_1011 :
    Nat :=
  ec27162_8072_1_562 ec27162_8072_1_231

omit g in
@[reducible] noncomputable def ec27162_8072_1_1013 :
    Nat :=
  ec27162_8072_1_584 ec27162_8072_1_209

omit g in
@[reducible] noncomputable def ec27162_8072_1_1015 :
    Nat :=
  ec27162_8072_1_587 ec27162_8072_1_215

omit g in
@[reducible] noncomputable def ec27162_8072_1_1017 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_915

omit g in
@[reducible] noncomputable def ec27162_8072_1_1025 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 21129)) ec27162_8072_1_832

omit g in
@[reducible] noncomputable def ec27162_8072_1_1026 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 209)) ec27162_8072_1_896

omit g in
@[reducible] noncomputable def ec27162_8072_1_1033 :
    Nat :=
  ec27162_8072_1_593 ec27162_8072_1_338

omit g in
@[reducible] noncomputable def ec27162_8072_1_1034 :
    Nat :=
  ec27162_8072_1_582 ec27162_8072_1_304

omit g in
@[reducible] noncomputable def ec27162_8072_1_1035 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_1006

omit g in
@[reducible] noncomputable def ec27162_8072_1_1036 :
    Nat :=
  ec27162_8072_1_579 ec27162_8072_1_298

omit g in
@[reducible] noncomputable def ec27162_8072_1_1039 :
    Nat :=
  Nat.mul (nat_lit 49) ec27162_8072_1_974

omit g in
@[reducible] noncomputable def ec27162_8072_1_1041 :
    Nat :=
  ec27162_8072_1_584 ec27162_8072_1_304

omit g in
@[reducible] noncomputable def ec27162_8072_1_1044 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_995

omit g in
@[reducible] noncomputable def ec27162_8072_1_1049 :
    Nat :=
  ec27162_8072_1_587 ec27162_8072_1_360

omit g in
@[reducible] noncomputable def ec27162_8072_1_1050 :
    Nat :=
  ec27162_8072_1_577 ec27162_8072_1_307

omit g in
@[reducible] noncomputable def ec27162_8072_1_1056 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_1011

omit g in
@[reducible] noncomputable def ec27162_8072_1_1058 :
    Nat :=
  ec27162_8072_1_556 ec27162_8072_1_307

omit g in
@[reducible] noncomputable def ec27162_8072_1_1060 :
    Nat :=
  Nat.mul (nat_lit 48) ec27162_8072_1_949

omit g in
@[reducible] noncomputable def ec27162_8072_1_1061 :
    Nat :=
  ec27162_8072_1_583 ec27162_8072_1_331

omit g in
@[reducible] noncomputable def ec27162_8072_1_1063 :
    Nat :=
  ec27162_8072_1_578 ec27162_8072_1_299

omit g in
@[reducible] noncomputable def ec27162_8072_1_1068 :
    Nat :=
  ec27162_8072_1_592 ec27162_8072_1_339

omit g in
@[reducible] noncomputable def ec27162_8072_1_1070 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_1013

omit g in
@[reducible] noncomputable def ec27162_8072_1_1072 :
    Nat :=
  Nat.mul (nat_lit 50) ec27162_8072_1_960

omit g in
@[reducible] noncomputable def ec27162_8072_1_1074 :
    Nat :=
  ec27162_8072_1_576 ec27162_8072_1_298

omit g in
@[reducible] noncomputable def ec27162_8072_1_1077 :
    Nat :=
  ec27162_8072_1_574 ec27162_8072_1_338

omit g in
@[reducible] noncomputable def ec27162_8072_1_1082 :
    Nat :=
  ec27162_8072_1_589 ec27162_8072_1_299

omit g in
@[reducible] noncomputable def ec27162_8072_1_1083 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_1001

omit g in
@[reducible] noncomputable def ec27162_8072_1_1084 :
    Nat :=
  ec27162_8072_1_552 ec27162_8072_1_360

omit g in
@[reducible] noncomputable def ec27162_8072_1_1085 :
    Nat :=
  Nat.mul (nat_lit 18) ec27162_8072_1_971

omit g in
@[reducible] noncomputable def ec27162_8072_1_1086 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_957

omit g in
@[reducible] noncomputable def ec27162_8072_1_1091 :
    Nat :=
  ec27162_8072_1_570 ec27162_8072_1_331

omit g in
@[reducible] noncomputable def ec27162_8072_1_1096 :
    Nat :=
  ec27162_8072_1_554 ec27162_8072_1_337

omit g in
@[reducible] noncomputable def ec27162_8072_1_1097 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_1004

omit g in
@[reducible] noncomputable def ec27162_8072_1_1100 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec27162_8072_1_985

omit g in
@[reducible] noncomputable def ec27162_8072_1_1104 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_986

omit g in
@[reducible] noncomputable def ec27162_8072_1_1105 :
    Nat :=
  ec27162_8072_1_25 ec27162_8072_1_981

omit g in
@[reducible] noncomputable def ec27162_8072_1_1110 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_1096

omit g in
@[reducible] noncomputable def ec27162_8072_1_1134 :
    Nat :=
  Nat.mul (nat_lit 6400) ec27162_8072_1_1068

omit g in
@[reducible] noncomputable def ec27162_8072_1_1136 :
    Nat :=
  Nat.add ec27162_8072_1_1058 (nat_lit 0)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1148 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_8072_1_1049

omit g in
@[reducible] noncomputable def ec27162_8072_1_1149 :
    Nat :=
  Nat.add ec27162_8072_1_1033 (nat_lit 0)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1185 :
    Nat :=
  ec27162_8072_1_121 ec27162_8072_1_1136

omit g in
@[reducible] noncomputable def ec27162_8072_1_1186 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_1149

omit g in
@[reducible] noncomputable def ec27162_8072_1_1195 :
    Nat :=
  Nat.add ec27162_8072_1_731 ec27162_8072_1_684

omit g in
@[reducible] noncomputable def ec27162_8072_1_1250 :
    Nat :=
  Nat.add ec27162_8072_1_611 ec27162_8072_1_823

omit g in
@[reducible] noncomputable def ec27162_8072_1_1251 :
    Nat :=
  Nat.add ec27162_8072_1_640 ec27162_8072_1_807

omit g in
@[reducible] noncomputable def ec27162_8072_1_1265 :
    Nat :=
  Nat.add ec27162_8072_1_696 ec27162_8072_1_914

omit g in
@[reducible] noncomputable def ec27162_8072_1_1267 :
    Nat :=
  Nat.add ec27162_8072_1_641 ec27162_8072_1_815

omit g in
@[reducible] noncomputable def ec27162_8072_1_1278 :
    Nat :=
  Nat.add ec27162_8072_1_856 ec27162_8072_1_919

omit g in
@[reducible] noncomputable def ec27162_8072_1_1280 :
    Nat :=
  Nat.add ec27162_8072_1_659 ec27162_8072_1_1017

omit g in
@[reducible] noncomputable def ec27162_8072_1_1302 :
    Nat :=
  Nat.add ec27162_8072_1_846 ec27162_8072_1_870

omit g in
@[reducible] noncomputable def ec27162_8072_1_1306 :
    Nat :=
  ec27162_8072_1_82 ec27162_8072_1_1265

omit g in
@[reducible] noncomputable def ec27162_8072_1_1309 :
    Nat :=
  ec27162_8072_1_82 ec27162_8072_1_1267

omit g in
@[reducible] noncomputable def ec27162_8072_1_1332 :
    Nat :=
  Nat.add ec27162_8072_1_906 ec27162_8072_1_982

omit g in
@[reducible] noncomputable def ec27162_8072_1_1334 :
    Nat :=
  Nat.add ec27162_8072_1_851 ec27162_8072_1_954

omit g in
@[reducible] noncomputable def ec27162_8072_1_1336 :
    Nat :=
  Nat.add ec27162_8072_1_911 ec27162_8072_1_990

omit g in
@[reducible] noncomputable def ec27162_8072_1_1348 :
    Nat :=
  ec27162_8072_1_82 ec27162_8072_1_1302

omit g in
@[reducible] noncomputable def ec27162_8072_1_1359 :
    Nat :=
  ec27162_8072_1_82 ec27162_8072_1_1278

omit g in
@[reducible] noncomputable def ec27162_8072_1_1367 :
    Nat :=
  Nat.add ec27162_8072_1_1083 ec27162_8072_1_901

omit g in
@[reducible] noncomputable def ec27162_8072_1_1369 :
    Nat :=
  Nat.add ec27162_8072_1_1035 ec27162_8072_1_842

omit g in
@[reducible] noncomputable def ec27162_8072_1_1371 :
    Nat :=
  Nat.add ec27162_8072_1_895 ec27162_8072_1_1086

omit g in
@[reducible] noncomputable def ec27162_8072_1_1374 :
    Nat :=
  Nat.add ec27162_8072_1_1044 ec27162_8072_1_813

omit g in
@[reducible] noncomputable def ec27162_8072_1_1378 :
    Nat :=
  Nat.add ec27162_8072_1_1084 ec27162_8072_1_802

omit g in
@[reducible] noncomputable def ec27162_8072_1_1380 :
    Nat :=
  Nat.add ec27162_8072_1_859 ec27162_8072_1_1039

omit g in
@[reducible] noncomputable def ec27162_8072_1_1384 :
    Nat :=
  Nat.add ec27162_8072_1_1056 ec27162_8072_1_884

omit g in
@[reducible] noncomputable def ec27162_8072_1_1392 :
    Nat :=
  Nat.add ec27162_8072_1_836 ec27162_8072_1_1085

omit g in
@[reducible] noncomputable def ec27162_8072_1_1393 :
    Nat :=
  Nat.add ec27162_8072_1_841 ec27162_8072_1_1070

omit g in
@[reducible] noncomputable def ec27162_8072_1_1396 :
    Nat :=
  ec27162_8072_1_88 ec27162_8072_1_1336

omit g in
@[reducible] noncomputable def ec27162_8072_1_1415 :
    Nat :=
  Nat.add ec27162_8072_1_1074 ec27162_8072_1_976

omit g in
@[reducible] noncomputable def ec27162_8072_1_1417 :
    Nat :=
  Nat.add ec27162_8072_1_967 ec27162_8072_1_1077

omit g in
@[reducible] noncomputable def ec27162_8072_1_1420 :
    Nat :=
  Nat.add ec27162_8072_1_1082 ec27162_8072_1_961

omit g in
@[reducible] noncomputable def ec27162_8072_1_1421 :
    Nat :=
  Nat.add ec27162_8072_1_905 ec27162_8072_1_1134

omit g in
@[reducible] noncomputable def ec27162_8072_1_1426 :
    Nat :=
  Nat.add ec27162_8072_1_998 ec27162_8072_1_1050

omit g in
@[reducible] noncomputable def ec27162_8072_1_1435 :
    Nat :=
  Nat.add ec27162_8072_1_829 ec27162_8072_1_1148

omit g in
@[reducible] noncomputable def ec27162_8072_1_1439 :
    Nat :=
  Nat.add ec27162_8072_1_868 ec27162_8072_1_1110

omit g in
@[reducible] noncomputable def ec27162_8072_1_1446 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 17)) ec27162_8072_1_1393

omit g in
@[reducible] noncomputable def ec27162_8072_1_1451 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 48)) ec27162_8072_1_1371

omit g in
@[reducible] noncomputable def ec27162_8072_1_1456 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 319999)) ec27162_8072_1_1374

omit g in
@[reducible] noncomputable def ec27162_8072_1_1457 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4799)) ec27162_8072_1_1384

omit g in
@[reducible] noncomputable def ec27162_8072_1_1489 :
    Nat :=
  ec27162_8072_1_82 ec27162_8072_1_1421

omit g in
@[reducible] noncomputable def ec27162_8072_1_1490 :
    Nat :=
  ec27162_8072_1_82 ec27162_8072_1_1439

omit g in
@[reducible] noncomputable def ec27162_8072_1_1499 :
    Nat :=
  ec27162_8072_1_121 ec27162_8072_1_1435

omit g in
@[reducible] noncomputable def ec27162_8072_1_1657 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec27162_8072_1_220 ec27162_8072_1_1516

omit g in
@[reducible] noncomputable def ec27162_8072_1_1689 :
    Nat :=
  Nat.add ec27162_8072_1_886 ec27162_8072_1_1426

omit g in
@[reducible] noncomputable def ec27162_8072_1_1691 :
    Nat :=
  Nat.add ec27162_8072_1_867 ec27162_8072_1_1415

omit g in
@[reducible] noncomputable def ec27162_8072_1_1703 :
    Nat :=
  Nat.add ec27162_8072_1_843 ec27162_8072_1_1417

omit g in
@[reducible] noncomputable def ec27162_8072_1_1705 :
    Nat :=
  Nat.add ec27162_8072_1_873 ec27162_8072_1_1420

omit g in
@[reducible] noncomputable def ec27162_8072_1_1708 :
    Nat :=
  Nat.add ec27162_8072_1_1378 ec27162_8072_1_1015

omit g in
@[reducible] noncomputable def ec27162_8072_1_1721 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ ec27162_8072_1_312 (ec27162_8072_1_1615 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1722 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec27162_8072_1_217 (ec27162_8072_1_1607 B)

omit g in
theorem ec27162_8072_1_1723 :
    ∀ (B : Real) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec27162_8072_1_234 (ec27162_8072_1_1630 B)) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec27162_8072_1_234 (ec27162_8072_1_1630 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 404) ec27162_8072_1_234 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec27162_8072_1_234 (ec27162_8072_1_1630 B)) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  fun (B : Real) ↦ ec27162_8072_1_334 (ec27162_8072_1_1630 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1726 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ ec27162_8072_1_312 (ec27162_8072_1_1630 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1739 :
    Nat :=
  Nat.add ec27162_8072_1_1380 ec27162_8072_1_1061

omit g in
@[reducible] noncomputable def ec27162_8072_1_1751 :
    Nat :=
  Nat.add ec27162_8072_1_1392 ec27162_8072_1_1041

omit g in
theorem ec27162_8072_1_1754 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1726 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_8072_1_1726 B)

omit g in
theorem ec27162_8072_1_1756 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1726 B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_8072_1_1726 B)

omit g in
theorem ec27162_8072_1_1757 :
    ∀ (B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1726 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1726 B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1726 B) (Nat.add k l) (Bool.or s t) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_1726 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1760 :
    Nat :=
  ec27162_8072_1_82 ec27162_8072_1_1691

omit g in
theorem ec27162_8072_1_1761 :
    ∀ (B y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1726 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1726 B) y l → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_1726 B) (Nat.add k l) Bool.true :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_1726 B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

omit g in
@[reducible] noncomputable def ec27162_8072_1_1763 :
    Nat :=
  ec27162_8072_1_121 ec27162_8072_1_1689

omit g in
@[reducible] noncomputable def ec27162_8072_1_1764 :
    Nat :=
  ec27162_8072_1_82 ec27162_8072_1_1705

omit g in
@[reducible] noncomputable def ec27162_8072_1_1766 :
    Nat :=
  ec27162_8072_1_100 ec27162_8072_1_1708

omit g in
@[reducible] noncomputable def ec27162_8072_1_1767 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_1703

omit g in
@[reducible] noncomputable def ec27162_8072_1_1793 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_1739

omit g in
@[reducible] noncomputable def ec27162_8072_1_1799 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1604584448) ec27162_8072_1_301 (ec27162_8072_1_1643 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1807 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_1751

omit g in
@[reducible] noncomputable def ec27162_8072_1_1819 :
    Nat :=
  Nat.add ec27162_8072_1_1489 ec27162_8072_1_1025

omit g in
@[reducible] noncomputable def ec27162_8072_1_1824 :
    Nat :=
  Nat.add ec27162_8072_1_1100 ec27162_8072_1_1457

omit g in
@[reducible] noncomputable def ec27162_8072_1_1828 :
    Nat :=
  Nat.add ec27162_8072_1_1490 ec27162_8072_1_1026

omit g in
@[reducible] noncomputable def ec27162_8072_1_1829 :
    Nat :=
  Nat.add ec27162_8072_1_1105 ec27162_8072_1_1456

omit g in
@[reducible] noncomputable def ec27162_8072_1_1849 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec27162_8072_1_644 ec27162_8072_1_1666

omit g in
@[reducible] noncomputable def ec27162_8072_1_1857 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec27162_8072_1_644 ec27162_8072_1_1667

omit g in
@[reducible] noncomputable def ec27162_8072_1_1874 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88616) ec27162_8072_1_450 ec27162_8072_1_1658

omit g in
@[reducible] noncomputable def ec27162_8072_1_1922 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec27162_8072_1_287 ec27162_8072_1_1728

omit g in
@[reducible] noncomputable def ec27162_8072_1_1930 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec27162_8072_1_316 ec27162_8072_1_1731

omit g in
@[reducible] noncomputable def ec27162_8072_1_1931 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec27162_8072_1_325 ec27162_8072_1_1733

omit g in
@[reducible] noncomputable def ec27162_8072_1_1932 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec27162_8072_1_355 ec27162_8072_1_1735

omit g in
@[reducible] noncomputable def ec27162_8072_1_1936 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705012) ec27162_8072_1_336 (ec27162_8072_1_1749 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1955 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1967 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec27162_8072_1_232 ec27162_8072_1_1800

omit g in
@[reducible] noncomputable def ec27162_8072_1_1978 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1981 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26532) ec27162_8072_1_510 (ec27162_8072_1_1741 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1993 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43235552526336) ec27162_8072_1_193 (ec27162_8072_1_1842 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2019 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000044) ec27162_8072_1_322 (ec27162_8072_1_1843 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2052 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3084) ec27162_8072_1_548 (ec27162_8072_1_1847 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2055 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14724) ec27162_8072_1_485 (ec27162_8072_1_1852 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2127 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ ec27162_8072_1_502 (ec27162_8072_1_2033 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2136 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ ec27162_8072_1_502 (ec27162_8072_1_2030 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec27162_8072_1_502 ec27162_8072_1_2047

omit g in
@[reducible] noncomputable def ec27162_8072_1_2148 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec27162_8072_1_502 ec27162_8072_1_2043

omit g in
@[reducible] noncomputable def ec27162_8072_1_2160 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 335240) ec27162_8072_1_491 (ec27162_8072_1_2031 H)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2192 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3298613220) ec27162_8072_1_363 (ec27162_8072_1_2088 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2208 :
    Nat :=
  Nat.add ec27162_8072_1_1334 ec27162_8072_1_1763

omit g in
@[reducible] noncomputable def ec27162_8072_1_2228 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33960960) ec27162_8072_1_526 (ec27162_8072_1_2111 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2241 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22356520) ec27162_8072_1_452 (ec27162_8072_1_2115 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2264 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12968) ec27162_8072_1_516 (ec27162_8072_1_2175 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2265 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33924) ec27162_8072_1_536 (ec27162_8072_1_2174 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2350 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18114680) ec27162_8072_1_466 (ec27162_8072_1_2307 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2355 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2391 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14148703232) ec27162_8072_1_367 (ec27162_8072_1_2337 H B)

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

@[reducible] noncomputable def ec74239_1547_1_308 :
    Nat :=
  Nat.add ec74239_1547_1_197 ec74239_1547_1_237

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


