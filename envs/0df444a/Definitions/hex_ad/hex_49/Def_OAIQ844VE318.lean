-- Prove2me | Definitions.hex_ad.hex_49.Def_OAIQ844VE318
-- name    : OAIQ844VE318
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:28:05.628659+00:00
-- url     : https://prove2.me/theorems/ad498c3a-9879-579b-a80c-fd848af6ae8d
-- title:
--   Definitions bundle OAIQ844VE318 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 121 declarations of OpenAI's Lean: 55 definitions and 66 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1010`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1016`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1032`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1040`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1048`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1052`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1076`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1087`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1088`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1095`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1112`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1156`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1377`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1389`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1416`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1422`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1433`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1434`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1444`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1448`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1458`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1488`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1495`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1699`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1759`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1765`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1804`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2254`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2303`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_557`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_564`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_580`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_588`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_591`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_609`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_636`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_665`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_704`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_725`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_820` and 15 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE300`, `OAIQ844VE301`, `OAIQ844VE302` and `OAIQ844VE303` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE334`, `OAIQ844VE335` and `OAIQ844VE336`.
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
import Definitions.hex_e0.hex_42.Def_OAIQ844VE300
import Definitions.hex_76.hex_d2.Def_OAIQ844VE301
import Definitions.hex_3c.hex_9b.Def_OAIQ844VE302
import Definitions.hex_15.hex_9b.Def_OAIQ844VE303

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

/-! ## Single correction -/

/-! ## Correcting -/

omit g [Fact p.Prime] in
theorem ec73929_6895_1_68 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.energy.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) E (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds.en (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a)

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
@[reducible] noncomputable def ec27162_8072_1_557 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_526

omit g in
@[reducible] noncomputable def ec27162_8072_1_564 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_450

omit g in
@[reducible] noncomputable def ec27162_8072_1_580 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_447

omit g in
@[reducible] noncomputable def ec27162_8072_1_588 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_526

omit g in
@[reducible] noncomputable def ec27162_8072_1_591 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_450

omit g in
@[reducible] noncomputable def ec27162_8072_1_609 :
    Nat :=
  ec27162_8072_1_580 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_636 :
    Nat :=
  ec27162_8072_1_588 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_665 :
    Nat :=
  ec27162_8072_1_564 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_704 :
    Nat :=
  ec27162_8072_1_591 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_725 :
    Nat :=
  ec27162_8072_1_557 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_820 :
    Nat :=
  ec27162_8072_1_588 ec27162_8072_1_93

omit g in
@[reducible] noncomputable def ec27162_8072_1_850 :
    Nat :=
  Nat.mul (nat_lit 2921) ec27162_8072_1_609

omit g in
@[reducible] noncomputable def ec27162_8072_1_855 :
    Nat :=
  ec27162_8072_1_564 ec27162_8072_1_40

omit g in
@[reducible] noncomputable def ec27162_8072_1_857 :
    Nat :=
  Nat.mul (nat_lit 833) ec27162_8072_1_704

omit g in
@[reducible] noncomputable def ec27162_8072_1_862 :
    Nat :=
  Nat.mul (nat_lit 5865) ec27162_8072_1_609

omit g in
@[reducible] noncomputable def ec27162_8072_1_880 :
    Nat :=
  ec27162_8072_1_591 ec27162_8072_1_40

omit g in
@[reducible] noncomputable def ec27162_8072_1_883 :
    Nat :=
  Nat.mul (nat_lit 7) ec27162_8072_1_704

omit g in
@[reducible] noncomputable def ec27162_8072_1_892 :
    Nat :=
  Nat.mul (nat_lit 5957) ec27162_8072_1_636

omit g in
@[reducible] noncomputable def ec27162_8072_1_920 :
    Nat :=
  Nat.mul (nat_lit 5865) ec27162_8072_1_725

omit g in
@[reducible] noncomputable def ec27162_8072_1_964 :
    Nat :=
  ec27162_8072_1_580 ec27162_8072_1_187

omit g in
@[reducible] noncomputable def ec27162_8072_1_992 :
    Nat :=
  ec27162_8072_1_591 ec27162_8072_1_198

omit g in
@[reducible] noncomputable def ec27162_8072_1_999 :
    Nat :=
  ec27162_8072_1_564 ec27162_8072_1_198

omit g in
@[reducible] noncomputable def ec27162_8072_1_1010 :
    Nat :=
  ec27162_8072_1_588 ec27162_8072_1_177

omit g in
@[reducible] noncomputable def ec27162_8072_1_1016 :
    Nat :=
  ec27162_8072_1_557 ec27162_8072_1_177

omit g in
@[reducible] noncomputable def ec27162_8072_1_1032 :
    Nat :=
  ec27162_8072_1_591 ec27162_8072_1_310

omit g in
@[reducible] noncomputable def ec27162_8072_1_1040 :
    Nat :=
  ec27162_8072_1_588 ec27162_8072_1_306

omit g in
@[reducible] noncomputable def ec27162_8072_1_1048 :
    Nat :=
  ec27162_8072_1_580 ec27162_8072_1_361

omit g in
@[reducible] noncomputable def ec27162_8072_1_1052 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_8072_1_992

omit g in
@[reducible] noncomputable def ec27162_8072_1_1076 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_999

omit g in
@[reducible] noncomputable def ec27162_8072_1_1087 :
    Nat :=
  Nat.mul (nat_lit 1280) ec27162_8072_1_1010

omit g in
@[reducible] noncomputable def ec27162_8072_1_1088 :
    Nat :=
  ec27162_8072_1_557 ec27162_8072_1_306

omit g in
@[reducible] noncomputable def ec27162_8072_1_1095 :
    Nat :=
  ec27162_8072_1_564 ec27162_8072_1_310

omit g in
@[reducible] noncomputable def ec27162_8072_1_1112 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_8072_1_1095

omit g in
@[reducible] noncomputable def ec27162_8072_1_1156 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_8072_1_1040

omit g in
@[reducible] noncomputable def ec27162_8072_1_1377 :
    Nat :=
  Nat.add ec27162_8072_1_892 ec27162_8072_1_1087

omit g in
@[reducible] noncomputable def ec27162_8072_1_1389 :
    Nat :=
  Nat.add ec27162_8072_1_1076 ec27162_8072_1_883

omit g in
@[reducible] noncomputable def ec27162_8072_1_1416 :
    Nat :=
  Nat.add ec27162_8072_1_920 ec27162_8072_1_1156

omit g in
@[reducible] noncomputable def ec27162_8072_1_1422 :
    Nat :=
  Nat.add ec27162_8072_1_964 ec27162_8072_1_1048

omit g in
@[reducible] noncomputable def ec27162_8072_1_1433 :
    Nat :=
  Nat.add ec27162_8072_1_1112 ec27162_8072_1_857

omit g in
@[reducible] noncomputable def ec27162_8072_1_1434 :
    Nat :=
  Nat.add ec27162_8072_1_1088 ec27162_8072_1_1016

omit g in
@[reducible] noncomputable def ec27162_8072_1_1444 :
    Nat :=
  ec27162_8072_1_56 ec27162_8072_1_1389

omit g in
@[reducible] noncomputable def ec27162_8072_1_1448 :
    Nat :=
  ec27162_8072_1_88 ec27162_8072_1_1377

omit g in
@[reducible] noncomputable def ec27162_8072_1_1458 :
    Nat :=
  Nat.add ec27162_8072_1_1052 ec27162_8072_1_1032

omit g in
@[reducible] noncomputable def ec27162_8072_1_1488 :
    Nat :=
  ec27162_8072_1_3 ec27162_8072_1_1416

omit g in
@[reducible] noncomputable def ec27162_8072_1_1495 :
    Nat :=
  ec27162_8072_1_82 ec27162_8072_1_1433

omit g in
@[reducible] noncomputable def ec27162_8072_1_1699 :
    Nat :=
  Nat.add ec27162_8072_1_1434 ec27162_8072_1_820

omit g in
theorem ec27162_8072_1_1717 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec27162_8072_1_234 (ec27162_8072_1_1615 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec27162_8072_1_234 (ec27162_8072_1_1615 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_234 d) :=
  fun (B : Real) ↦ ec27162_8072_1_324 (ec27162_8072_1_1615 B)

omit g in
theorem ec27162_8072_1_1736 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec27162_8072_1_234 (ec27162_8072_1_1615 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec27162_8072_1_234 (ec27162_8072_1_1615 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_234 d) :=
  fun (B : Real) ↦ ec27162_8072_1_288 (ec27162_8072_1_1615 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1759 :
    Nat :=
  Nat.add ec27162_8072_1_855 ec27162_8072_1_1458

omit g in
@[reducible] noncomputable def ec27162_8072_1_1765 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 327679)) ec27162_8072_1_1699

omit g in
@[reducible] noncomputable def ec27162_8072_1_1804 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2559)) ec27162_8072_1_1759

omit g in
theorem ec27162_8072_1_1850 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88616) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88616) ec27162_8072_1_450 ec27162_8072_1_1658 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88616) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88616) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88616) ec27162_8072_1_450 ec27162_8072_1_1658) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_450 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 88616) ec27162_8072_1_450 ec27162_8072_1_1658

omit g in
theorem ec27162_8072_1_1855 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88616) ec27162_8072_1_450 ec27162_8072_1_1658 ec27162_8072_1_450 ec27162_8072_1_1658 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 88616) ec27162_8072_1_450 ec27162_8072_1_1658

omit g in
theorem ec27162_8072_1_1865 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88616) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88616) ec27162_8072_1_450 ec27162_8072_1_1658 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88616) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88616) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88616) ec27162_8072_1_450 ec27162_8072_1_1658 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 88616) ec27162_8072_1_450 ec27162_8072_1_1658

omit g in
theorem ec27162_8072_1_1866 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88616) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88616) ec27162_8072_1_450 ec27162_8072_1_1658 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88616) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88616) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88616) ec27162_8072_1_450 ec27162_8072_1_1658) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_450 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 88616) ec27162_8072_1_450 ec27162_8072_1_1658

omit g in
theorem ec27162_8072_1_1873 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_8072_1_490 ec27162_8072_1_1666 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec27162_8072_1_490 ec27162_8072_1_1666) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_490 d) :=
  ec27162_8072_1_693 ec27162_8072_1_1666

omit g in
theorem ec27162_8072_1_1880 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_8072_1_490 ec27162_8072_1_1666 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec27162_8072_1_490 ec27162_8072_1_1666) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_490 d) :=
  ec27162_8072_1_715 ec27162_8072_1_1666

omit g in
theorem ec27162_8072_1_1881 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1849 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1849 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_8072_1_1849

omit g in
theorem ec27162_8072_1_1886 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1874 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1874 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1874 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_8072_1_1874

omit g in
theorem ec27162_8072_1_1887 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1874 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1874 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_8072_1_1874

omit g in
theorem ec27162_8072_1_1890 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1849 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1849 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_8072_1_1849

omit g in
theorem ec27162_8072_1_1891 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1874 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1874 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_8072_1_1874

omit g in
theorem ec27162_8072_1_1893 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1874 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1874 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1874 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_8072_1_1874

omit g in
theorem ec27162_8072_1_1894 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1849 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1849 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_8072_1_1849

omit g in
theorem ec27162_8072_1_1895 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1849 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1849 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1849 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_8072_1_1849

omit g in
theorem ec27162_8072_1_1897 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1849 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1849 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1849 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_8072_1_1849

omit g in
theorem ec27162_8072_1_1898 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1874 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1874 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_8072_1_1874

omit g in
theorem ec27162_8072_1_1912 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec27162_8072_1_355 ec27162_8072_1_1735 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec27162_8072_1_355 ec27162_8072_1_1735) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_355 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 50700) ec27162_8072_1_355 ec27162_8072_1_1735

omit g in
theorem ec27162_8072_1_1943 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1932 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1932 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_8072_1_1932

omit g in
theorem ec27162_8072_1_2117 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_2030 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_2030 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_290 d) :=
  fun (B : Real) ↦ ec27162_8072_1_514 (ec27162_8072_1_2030 B)

omit g in
theorem ec27162_8072_1_2120 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1849 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_8072_1_276) ec27162_8072_1_752 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_1849 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276)) (Nat.mul n ec27162_8072_1_752) :=
  ec27162_8072_1_1890 ec27162_8072_1_276 ec27162_8072_1_752

omit g in
theorem ec27162_8072_1_2132 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_2030 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_8072_1_290 (ec27162_8072_1_2030 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_290 d) :=
  fun (B : Real) ↦ ec27162_8072_1_509 (ec27162_8072_1_2030 B)

omit g in
theorem ec27162_8072_1_2142 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2136 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2136 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_2136 B)

omit g in
theorem ec27162_8072_1_2145 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 ec27162_8072_1_2043 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_8072_1_290 ec27162_8072_1_2043) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_290 d) :=
  ec27162_8072_1_509 ec27162_8072_1_2043

omit g in
theorem ec27162_8072_1_2146 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2136 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2136 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_2136 B)

omit g in
theorem ec27162_8072_1_2147 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_8072_1_290 ec27162_8072_1_2043 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_8072_1_290 ec27162_8072_1_2043) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_290 d) :=
  ec27162_8072_1_514 ec27162_8072_1_2043

omit g in
theorem ec27162_8072_1_2172 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_2148 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_2148 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_8072_1_2148

omit g in
theorem ec27162_8072_1_2176 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_2148 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_8072_1_2148 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_8072_1_2148

omit g in
theorem ec27162_8072_1_2194 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3298613220) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3298613220) ec27162_8072_1_363 (ec27162_8072_1_2088 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3298613220) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3298613220) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3298613220) ec27162_8072_1_363 (ec27162_8072_1_2088 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_363 d) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3298613220) ec27162_8072_1_363 (ec27162_8072_1_2088 H B)

omit g in
theorem ec27162_8072_1_2195 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3298613220) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3298613220) ec27162_8072_1_363 (ec27162_8072_1_2088 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3298613220) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3298613220) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3298613220) ec27162_8072_1_363 (ec27162_8072_1_2088 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_363 d) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3298613220) ec27162_8072_1_363 (ec27162_8072_1_2088 H B)

omit g in
theorem ec27162_8072_1_2197 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2192 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2192 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_2192 H B)

omit g in
theorem ec27162_8072_1_2200 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2192 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2192 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_8072_1_2192 H B)

omit g in
theorem ec27162_8072_1_2204 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2192 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2192 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_2192 H B)

omit g in
theorem ec27162_8072_1_2223 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33960960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33960960) ec27162_8072_1_526 (ec27162_8072_1_2111 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33960960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33960960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33960960) ec27162_8072_1_526 (ec27162_8072_1_2111 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_526 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 33960960) ec27162_8072_1_526 (ec27162_8072_1_2111 B)

omit g in
theorem ec27162_8072_1_2224 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33960960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33960960) ec27162_8072_1_526 (ec27162_8072_1_2111 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33960960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33960960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33960960) ec27162_8072_1_526 (ec27162_8072_1_2111 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_526 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 33960960) ec27162_8072_1_526 (ec27162_8072_1_2111 B)

omit g in
theorem ec27162_8072_1_2226 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33960960) ec27162_8072_1_526 (ec27162_8072_1_2111 B) ec27162_8072_1_526 (ec27162_8072_1_2111 B) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 33960960) ec27162_8072_1_526 (ec27162_8072_1_2111 B)

omit g in
theorem ec27162_8072_1_2229 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33960960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33960960) ec27162_8072_1_526 (ec27162_8072_1_2111 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33960960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33960960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33960960) ec27162_8072_1_526 (ec27162_8072_1_2111 B) d t :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 33960960) ec27162_8072_1_526 (ec27162_8072_1_2111 B)

omit g in
theorem ec27162_8072_1_2234 :
    ∀ (B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2228 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2228 B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2228 B) (Nat.add k l) (Bool.or s t) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_2228 B)

omit g in
theorem ec27162_8072_1_2237 :
    ∀ (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2228 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2228 B) (Nat.mul (Nat.succ n) k) s :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_8072_1_2228 B)

omit g in
theorem ec27162_8072_1_2240 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2228 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2228 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_2228 B)

omit g in
theorem ec27162_8072_1_2242 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2228 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2228 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_2228 B)

omit g in
theorem ec27162_8072_1_2246 :
    ∀ (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2228 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2228 B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2228 B) (Nat.add k l) Bool.true :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_2228 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2254 :
    Nat :=
  Nat.add ec27162_8072_1_1448 ec27162_8072_1_1765

omit g in
@[reducible] noncomputable def ec27162_8072_1_2303 :
    Nat :=
  Nat.add ec27162_8072_1_1495 ec27162_8072_1_1804

omit g in
theorem ec27162_8072_1_2342 :
    ∀ (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2228 B) ec27162_8072_1_276 ec27162_8072_1_636 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2228 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_636) :=
  fun (B : Real) ↦ ec27162_8072_1_2240 B ec27162_8072_1_276 ec27162_8072_1_636

omit g in
theorem ec27162_8072_1_2395 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14148703232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14148703232) ec27162_8072_1_367 (ec27162_8072_1_2337 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14148703232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14148703232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14148703232) ec27162_8072_1_367 (ec27162_8072_1_2337 H B) d t :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 14148703232) ec27162_8072_1_367 (ec27162_8072_1_2337 H B)

omit g in
theorem ec27162_8072_1_2396 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14148703232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14148703232) ec27162_8072_1_367 (ec27162_8072_1_2337 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14148703232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14148703232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14148703232) ec27162_8072_1_367 (ec27162_8072_1_2337 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_367 d) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 14148703232) ec27162_8072_1_367 (ec27162_8072_1_2337 H B)

omit g in
theorem ec27162_8072_1_2398 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14148703232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14148703232) ec27162_8072_1_367 (ec27162_8072_1_2337 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14148703232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14148703232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14148703232) ec27162_8072_1_367 (ec27162_8072_1_2337 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_367 d) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 14148703232) ec27162_8072_1_367 (ec27162_8072_1_2337 H B)

omit g in
theorem ec27162_8072_1_2401 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2391 H B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2391 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_2391 H B)

omit g in
theorem ec27162_8072_1_2402 :
    ∀ (H B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2391 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2391 H B) (Nat.mul (Nat.succ n) k) s :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_8072_1_2391 H B)

omit g in
theorem ec27162_8072_1_2405 :
    ∀ (H B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2391 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2391 H B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2391 H B) (Nat.add k l) Bool.true :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_2391 H B)

omit g in
theorem ec27162_8072_1_2409 :
    ∀ (H B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2391 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2391 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_2391 H B)

omit g in
theorem ec27162_8072_1_2446 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7236224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7236224) ec27162_8072_1_447 (ec27162_8072_1_2384 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7236224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7236224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7236224) ec27162_8072_1_447 (ec27162_8072_1_2384 H B) d t :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7236224) ec27162_8072_1_447 (ec27162_8072_1_2384 H B)

omit g in
theorem ec27162_8072_1_2450 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7236224) ec27162_8072_1_447 (ec27162_8072_1_2384 H B) ec27162_8072_1_447 (ec27162_8072_1_2384 H B) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7236224) ec27162_8072_1_447 (ec27162_8072_1_2384 H B)

omit g in
theorem ec27162_8072_1_2489 :
    ∀ (H B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2391 H B) ec27162_8072_1_276 ec27162_8072_1_505 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2391 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_505) :=
  fun (H B : Real) ↦ ec27162_8072_1_2401 H B ec27162_8072_1_276 ec27162_8072_1_505

omit g in
theorem ec27162_8072_1_2575 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88616) ec27162_8072_1_450 ec27162_8072_1_1658 ec27162_8072_1_310 ec27162_8072_1_1376 :=
  ec27162_8072_1_1865 ec27162_8072_1_310 ec27162_8072_1_144 ec27162_8072_1_1376 ec27162_8072_1_1855

omit g in
theorem ec27162_8072_1_2694 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33960960) ec27162_8072_1_526 (ec27162_8072_1_2111 B) ec27162_8072_1_306 (ec27162_8072_1_1956 B) :=
  fun (B : Real) ↦ ec27162_8072_1_2229 B ec27162_8072_1_306 (ec27162_8072_1_109 B) (ec27162_8072_1_1956 B) (ec27162_8072_1_2226 B)

omit g in
theorem ec27162_8072_1_2698 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88616) ec27162_8072_1_450 ec27162_8072_1_1658 ec27162_8072_1_198 ec27162_8072_1_1161 :=
  ec27162_8072_1_1865 ec27162_8072_1_198 ec27162_8072_1_137 ec27162_8072_1_1161 ec27162_8072_1_2575

omit g in
theorem ec27162_8072_1_2760 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88616) ec27162_8072_1_450 ec27162_8072_1_1658 ec27162_8072_1_40 ec27162_8072_1_649 :=
  ec27162_8072_1_1865 ec27162_8072_1_40 ec27162_8072_1_135 ec27162_8072_1_649 ec27162_8072_1_2698

omit g in
theorem ec27162_8072_1_2761 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14148703232) ec27162_8072_1_367 (ec27162_8072_1_2337 H B) ec27162_8072_1_200 (ec27162_8072_1_1816 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_2395 H B ec27162_8072_1_200 (ec27162_8072_1_1564 H B) (ec27162_8072_1_1816 H B) (ec27162_8072_1_2397 H B)

omit g in
theorem ec27162_8072_1_2778 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7236224) ec27162_8072_1_447 (ec27162_8072_1_2384 H B) ec27162_8072_1_361 (ec27162_8072_1_2319 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_2446 H B ec27162_8072_1_361 (ec27162_8072_1_108 H) (ec27162_8072_1_2319 H B) (ec27162_8072_1_2450 H B)

omit g in
theorem ec27162_8072_1_2793 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33960960) ec27162_8072_1_526 (ec27162_8072_1_2111 B) ec27162_8072_1_177 (ec27162_8072_1_1725 B) :=
  fun (B : Real) ↦ ec27162_8072_1_2229 B ec27162_8072_1_177 ec27162_8072_1_151 (ec27162_8072_1_1725 B) (ec27162_8072_1_2694 B)

omit g in
theorem ec27162_8072_1_2838 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14148703232) ec27162_8072_1_367 (ec27162_8072_1_2337 H B) ec27162_8072_1_101 ec27162_8072_1_700 :=
  fun (H B : Real) ↦ ec27162_8072_1_2395 H B ec27162_8072_1_101 (ec27162_8072_1_1526 H B) ec27162_8072_1_700 (ec27162_8072_1_2761 H B)

omit g in
theorem ec27162_8072_1_2861 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33960960) ec27162_8072_1_526 (ec27162_8072_1_2111 B) ec27162_8072_1_93 ec27162_8072_1_663 :=
  fun (B : Real) ↦ ec27162_8072_1_2229 B ec27162_8072_1_93 (ec27162_8072_1_1410 B) ec27162_8072_1_663 (ec27162_8072_1_2793 B)

omit g in
theorem ec27162_8072_1_2870 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7236224) ec27162_8072_1_447 (ec27162_8072_1_2384 H B) ec27162_8072_1_187 (ec27162_8072_1_1875 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_2446 H B ec27162_8072_1_187 (ec27162_8072_1_1410 B) (ec27162_8072_1_1875 H B) (ec27162_8072_1_2778 H B)

omit g in
theorem ec27162_8072_1_2892 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7236224) ec27162_8072_1_447 (ec27162_8072_1_2384 H B) ec27162_8072_1_122 ec27162_8072_1_653 :=
  fun (H B : Real) ↦ ec27162_8072_1_2446 H B ec27162_8072_1_122 (ec27162_8072_1_1564 H B) ec27162_8072_1_653 (ec27162_8072_1_2870 H B)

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

@[reducible] noncomputable def ec74239_1547_1_336 :
    Nat :=
  ec74239_1547_1_298 ec74239_1547_1_42

@[reducible] noncomputable def ec74239_1547_1_347 :
    Nat :=
  ec74239_1547_1_301 ec74239_1547_1_81

@[reducible] noncomputable def ec74239_1547_1_358 :
    Nat :=
  ec74239_1547_1_298 ec74239_1547_1_123

@[reducible] noncomputable def ec74239_1547_1_502 :
    Nat :=
  Nat.add ec74239_1547_1_347 ec74239_1547_1_358

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


